import FLatticePaper.Section9.IdentMeetStd
import FLatticePaper.Tiles.AltItem3
import FLatticePaper.Tiles.ConnectedAltL

/-! # The leaves of a tile decomposition meet: the alternate tiles (the proof of Proposition 9.2)

Without correction, the leaves of an alternate tile are six standard copies, in two halves of
three, and the alternate parent. The alternate parent meets a copy of each half at a corner of one
of its own standard pieces, and the copies of a half meet at standard corners. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-! ### The alternate tiles without correction -/

theorem Meet.dom_aOdd {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) :
    (f u).aOdd.dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hd3, -⟩ := (hf u).1.2.2.1
  rw [hd3, (JointFamilyPaper.paper_altBdry u).1]

theorem Meet.dom_aEven {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) :
    (f u).aEven.dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd4⟩ := (hf u).1.2.2.1
  rw [hd4, (JointFamilyPaper.paper_altBdry u).2]

/-- The alternate copy of the odd register. -/
private abbrev regJ (f : Word → JSlice) (w : Word) : PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).aOdd)
    (fun u => (below f w u).aEven) (regsAt w).1 true

/-- The alternate copy of the even register. -/
private abbrev Meet.regH (f : Word → JSlice) (w : Word) : PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).aOdd)
    (fun u => (below f w u).aEven) (regsAt w).2 false

theorem Meet.dom_regJ {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w u : Word}
    (hu : (regsAt w).1 = some u) :
    (regJ f w).dom = SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u := by
  simp only [regJ, hu, regOdo]
  rw [JointRot.below_of_lt f w u (JointInduction.regsAt_lt w u (Or.inl hu))]
  exact Meet.dom_aOdd hf u

theorem Meet.dom_regH {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w u : Word}
    (hu : (regsAt w).2 = some u) :
    (Meet.regH f w).dom = SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u := by
  simp only [Meet.regH, hu, regOdo]
  rw [JointRot.below_of_lt f w u (JointInduction.regsAt_lt w u (Or.inr hu))]
  exact Meet.dom_aEven hf u

/-- The omissions of a source that is not a base word are empty. -/
private theorem omit_nonbase (p : JointFamily.Piece) {r : Option Word} {u : Word}
    (hr : r = some u) (hu : ¬ Standard.IsBase u) (t : TileType) (c : Site) :
    c ∉ (Leaf.mk p (regSrc r t)).omit := by
  have hne : u ≠ [] := fun h => hu (Or.inl h)
  subst hr
  cases t <;> simp [Leaf.omit, regSrc, baseOmit, baseOmitListed, hu, hne]

/-- The seven leaves of the odd alternate tile without correction. -/
abbrev Meet.jLeaf (f : Word → JSlice) (w : Word) : ℕ → Leaf
  | 0 => ⟨stdPiece (Meet.regP f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus))
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus)), regSrc (regsAt w).1 .P⟩
  | 1 => ⟨stdPiece (Meet.regP f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus) +
        (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1)
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus) + aP2 w), regSrc (regsAt w).1 .P⟩
  | 2 => ⟨stdPiece (Meet.regP f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus))
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus)), regSrc (regsAt w).1 .P⟩
  | 3 => ⟨stdPiece (Meet.regP f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus) +
        (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1)
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus) + aP2 w), regSrc (regsAt w).1 .P⟩
  | 4 => ⟨stdPiece (Meet.regQ f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .q1Plus))
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .q1Plus)), regSrc (regsAt w).2 .Q⟩
  | 5 => ⟨stdPiece (Meet.regQ f w) (altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .q1Minus))
      (altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .q1Minus)), regSrc (regsAt w).2 .Q⟩
  | _ => ⟨stdPiece (Meet.regH f w) (altOff w (if W1Odd w then (1, 1, -1, 0) else (0, 1, 1, 0)))
      (altAff w (if W1Odd w then (1, 1, -1, 0) else (0, 1, 1, 0))), regSrc (regsAt w).2 .H⟩

/-- Without the correction after a `2`, the leaves of the odd alternate tile are its six
standard copies and the alternate parent. -/
theorem Meet.leaves_J_plain (f : Word → JSlice) (v : Word) (d : Digit)
    (hd : d ≠ Digit.two) :
    leaves f (v ++ [d]) .J = [Meet.jLeaf f (v ++ [d]) 0, Meet.jLeaf f (v ++ [d]) 1,
      Meet.jLeaf f (v ++ [d]) 2, Meet.jLeaf f (v ++ [d]) 3, Meet.jLeaf f (v ++ [d]) 4,
      Meet.jLeaf f (v ++ [d]) 5, Meet.jLeaf f (v ++ [d]) 6] := by
  cases ho : W1Odd (v ++ [d]) <;>
    simp [leaves, tileAltOddPieces, expand, SurgicalAlt.altTypeOf, SurgicalAlt.altQ1Coeff, hd,
      ho, Meet.jLeaf]

/-! ### Points of an alternate tile from its standard pieces -/

theorem Meet.altEven_Q {v u : Word} (hv : ¬ Standard.IsBase v) (hu : (regsAt v).2 = some u)
    {b c : Site}
    (hb : b ∈ AltPieces.evenQOffs (phase v == 1) (parentsAt v).odd (parentsAt v).even)
    (hc : c ∈ Standard.evenTile u) :
    b + c ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles v := by
  refine AltItem3.mem_altEven_of_Q _ hv hb ?_
  rw [Standard.mem_shift, (WeakStepPaper.regsAt_tiles v).2.2.1 u hu]
  simpa using hc

theorem Meet.altEven_P {v u : Word} (hv : ¬ Standard.IsBase v) (hu : (regsAt v).1 = some u)
    {b c : Site}
    (hb : b ∈ AltPieces.evenPOffs (phase v == 1) (parentsAt v).odd (parentsAt v).even)
    (hc : c ∈ Standard.oddTile u) :
    b + c ∈ SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles v := by
  refine AltItem3.mem_altEven_of_P _ hv hb ?_
  rw [Standard.mem_shift, (WeakStepPaper.regsAt_tiles v).1 u hu]
  simpa using hc

private theorem altOdd_Q {v u : Word} (hv : ¬ Standard.IsBase v) (hu : (regsAt v).2 = some u)
    {b c : Site}
    (hb : b ∈ AltPieces.oddQOffs (phase v == 1) (parentsAt v).odd (parentsAt v).even)
    (hc : c ∈ Standard.evenTile u) :
    b + c ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles v := by
  refine AltItem3.mem_altOdd_of_Q _ hv hb ?_
  rw [Standard.mem_shift, (WeakStepPaper.regsAt_tiles v).2.2.1 u hu]
  simpa using hc

theorem Meet.altOdd_P {v u : Word} (hv : ¬ Standard.IsBase v) (hu : (regsAt v).1 = some u)
    {b c : Site}
    (hb : b ∈ AltPieces.oddPOffs (phase v == 1) (parentsAt v).odd (parentsAt v).even)
    (hc : c ∈ Standard.oddTile u) :
    b + c ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles v := by
  refine AltItem3.mem_altOdd_of_P _ hv hb ?_
  rw [Standard.mem_shift, (WeakStepPaper.regsAt_tiles v).1 u hu]
  simpa using hc

/-- The coefficients of the alternate parent of the even alternate tile after the letter `d`
(`altP1Coeff`). -/
abbrev Meet.hc (o : Bool) (d : Digit) : SurgicalAlt.AltCoeff :=
  if o then (if d = .one then (0, 1, 1, 0) else (0, 0, 2, 1))
  else (if d = .one then (1, 1, -1, 0) else (0, 0, 0, 1))

/-- The offset of a standard copy in the odd alternate tile of `w`. -/
abbrev Meet.aoJ (w : Word) (x : AltP0Piece) : Site :=
  altOff w (SurgicalAlt.altP0Coeff (W1Odd w) x)

/-- The offset of a standard copy in the even alternate tile of `w`. -/
abbrev Meet.aoH (w : Word) (x : AltQ0Piece) : Site :=
  altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) x)

/-- The offsets of the standard pieces of the alternate tiles of `v` (`AltPieces`). -/
abbrev Meet.oQ0 (v : Word) (x : AltQ0Piece) : Site :=
  AltRotStep.offQ0 (phase v == 1) (parentsAt v).odd (parentsAt v).even x

private abbrev sQ0 (v : Word) : Site :=
  AltRotStep.shQ (phase v == 1) (parentsAt v).odd (parentsAt v).even

abbrev Meet.oP0 (v : Word) (x : AltP0Piece) : Site :=
  AltRotStep.offP0 (phase v == 1) (parentsAt v).odd (parentsAt v).even x

abbrev Meet.sP0 (v : Word) : Site :=
  AltRotStep.shP (phase v == 1) (parentsAt v).odd (parentsAt v).even

/-- The vector identities after one letter: every vector in the numerators and denominators of
the parents of `v`, both coordinates by `ring`. -/
local macro "geo_eq " h:ident h':ident h'':ident : tactic =>
  `(tactic| (ext <;> simp only [$h:ident, $h':ident, $h'':ident, Meet.aoJ, Meet.aoH, Meet.oQ0, sQ0,
    Meet.oP0, Meet.sP0, Meet.hc, altOff, SurgicalAlt.coeffOff, ↓reduceIte, reduceCtorEq,
    SurgicalAlt.altP0Coeff,
    SurgicalAlt.altQ0Coeff, altShifts, AltRotStep.offQ0, AltRotStep.offP0, AltRotStep.shP,
    AltRotStep.shQ, ConnectedAltL.W1Odd_snoc_one, ConnectedAltL.W1Odd_snoc_two,
    ConnectedAltL.W1Odd_snoc_three, vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;> ring))

/-- A letter after a word that is not a base word gives a word that is not a base word. -/
private theorem nonbase_snoc {v : Word} (hv : ¬ Standard.IsBase v) (d : Digit) :
    ¬ Standard.IsBase (v ++ [d]) := by
  intro h
  apply hv
  rcases h with h | h | h
  · simp at h
  · exact Or.inr (Or.inl fun x hx => h x (by simp [hx]))
  · exact Or.inr (Or.inr fun x hx => h x (by simp [hx]))

/-- Membership in a list of seven by position. -/
theorem Meet.mem7 {α : Type} (a : ℕ → α) (i : ℕ) (hi : i < 7) :
    a i ∈ [a 0, a 1, a 2, a 3, a 4, a 5, a 6] := by
  interval_cases i <;> simp

/-- The leaves of the odd alternate tile without correction meet, when the word before the last
letter is not a base word: the alternate parent meets a copy of each half at a corner of one of
its own standard pieces. -/
theorem Meet.meet_J_plain {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w v : Word} {d : Digit}
    (hw : w = v ++ [d]) (hd : d ≠ Digit.two) (hv : ¬ Standard.IsBase v) :
    ∀ l ∈ leaves f w .J, ∀ l' ∈ leaves f w .J, Relation.ReflTransGen (LeavesMeet f w .J) l l' := by
  have hb : ¬ Standard.IsBase w := hw ▸ nonbase_snoc hv d
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  obtain ⟨⟨r1, g1⟩, ⟨r2, g2⟩⟩ := JointRot.regs_some v hv
  have h2v : (regsAt w).2 = some v := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    cases d <;> simp_all [SurgicalWeak.regStep]
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  have hH := Meet.dom_regH hf h2v
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨sa, sb⟩ := Meet.regP_periods g1
  obtain ⟨ta, tb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners r1 sa sb
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners r2 ta tb
  have hL : leaves f w .J = [Meet.jLeaf f w 0, Meet.jLeaf f w 1, Meet.jLeaf f w 2, Meet.jLeaf f w 3,
      Meet.jLeaf f w 4, Meet.jLeaf f w 5, Meet.jLeaf f w 6] := hw ▸ Meet.leaves_J_plain f v d hd
  have m : ∀ i, i < 7 → Meet.jLeaf f w i ∈ leaves f w .J := fun i hi => by
    rw [hL]; exact Meet.mem7 (Meet.jLeaf f w) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have oH := fun p c => omit_nonbase p h2v hv .H c
  refine Meet.meet_of_hub (Meet.jLeaf f w 6) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases d with _ | _ | _
  · -- the last letter `1`
    cases hW : W1Odd v <;> have hW' := hW <;> simp only [W1Odd] at hW'
    · -- `W_1` even at `v`
      have c64 := Meet.altEven_P hv g1 (b := Meet.oQ0 v .p1Plus)
        (by simp [AltPieces.evenPOffs]) (SPH _ SP0)
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoJ w .q1Plus + (vQ1 w + vQ2 w + (1, -1) - vQ1 w))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ (QH _ QX) (by geo_eq hw hW hW') (oQ _ _))
      have c65 := Meet.altEven_P hv g1 (b := Meet.oQ0 v .p1Minus)
        (by simp [AltPieces.evenPOffs]) SP0
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoJ w .q1Minus + vQ1 w)
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoJ w .q1Plus + (0 : Site))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP PX (by geo_eq hw hW hW') (oP _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoJ w .q1Plus + (vQ1 w + vQ2 w + (1, -1) - ((1, 0) : Site)))
        (Meet.mem_sites_std hQ (QH _ Q1) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ PY) (by geo_eq hw hW hW') (oP _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoJ w .q1Minus + ((1, 0) : Site))
        (Meet.mem_sites_std hQ Q1 (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ PX) (by geo_eq hw hW hW') (oP _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
    · -- `W_1` odd at `v`
      have c64 := Meet.altEven_P hv g1 (b := Meet.oQ0 v .p1Plus)
        (by simp [AltPieces.evenPOffs]) (SPH _ SPX)
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoJ w .q1Plus + (vQ1 w + vQ2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
      have c65 := Meet.altEven_P hv g1 (b := Meet.oQ0 v .p1Minus)
        (by simp [AltPieces.evenPOffs]) SPX
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoJ w .q1Minus + (0 : Site))
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoJ w .q1Plus + vQ1 w)
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP P0 (by geo_eq hw hW hW') (oP _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0)))
        (Meet.mem_sites_std hQ QY (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP P1 (by geo_eq hw hW hW') (oP _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - (vQ2 w + (1, 0))))
        (Meet.mem_sites_std hQ (QH _ QY) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ P1) (by geo_eq hw hW hW') (oP _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - vQ1 w))
        (Meet.mem_sites_std hQ (QH _ QX) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ P0) (by geo_eq hw hW hW') (oP _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
  · exact absurd rfl hd
  · -- the last letter `3`
    cases hW : W1Odd v <;> have hW' := hW <;> simp only [W1Odd] at hW'
    · -- `W_1` even at `v`
      have c64 := Meet.altEven_Q hv g2 (b := sQ0 v + Meet.oQ0 v .dsQ1Plus)
        (by simp [AltPieces.evenQOffs]) (SQH _ SQ0)
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoJ w .q1Plus + (vQ1 w + vQ2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
      have c65 := Meet.altEven_Q hv g2 (b := Meet.oQ0 v .dsQ1Minus)
        (by simp [AltPieces.evenQOffs]) SQ0
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoJ w .q1Minus + (0 : Site))
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoJ w .q1Plus + vQ1 w)
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP P0 (by geo_eq hw hW hW') (oP _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0)))
        (Meet.mem_sites_std hQ QY (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP P1 (by geo_eq hw hW hW') (oP _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - (vQ2 w + (1, 0))))
        (Meet.mem_sites_std hQ (QH _ QY) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ P1) (by geo_eq hw hW hW') (oP _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - vQ1 w))
        (Meet.mem_sites_std hQ (QH _ QX) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ P0) (by geo_eq hw hW hW') (oP _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
    · -- `W_1` odd at `v`
      have c64 := Meet.altEven_Q hv g2 (b := sQ0 v + Meet.oQ0 v .dsQ1Plus)
        (by simp [AltPieces.evenQOffs]) SQY
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ QY (by geo_eq hw hW hW') (oQ _ _))
      have c65 := Meet.altEven_Q hv g2 (b := Meet.oQ0 v .dsQ1Minus)
        (by simp [AltPieces.evenQOffs]) SQX
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoJ w .q1Minus + vQ1 w)
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoJ w .q1Plus + (0 : Site))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP PX (by geo_eq hw hW hW') (oP _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoJ w .q1Plus + (vQ1 w + vQ2 w + (1, -1) - ((1, 0) : Site)))
        (Meet.mem_sites_std hQ (QH _ Q1) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ PY) (by geo_eq hw hW hW') (oP _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoJ w .q1Minus + ((1, 0) : Site))
        (Meet.mem_sites_std hQ Q1 (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoJ w .q1Minus + (vQ1 w + vQ2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
        (Meet.mem_sites_std hP (PH _ PX) (by geo_eq hw hW hW') (oP _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl

/-- The seven leaves of the even alternate tile without correction. -/
abbrev Meet.hLeaf (f : Word → JSlice) (w : Word) (d : Digit) : ℕ → Leaf
  | 0 => ⟨stdPiece (Meet.regQ f w) (Meet.aoH w .dsQ1Plus)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)), regSrc (regsAt w).2 .Q⟩
  | 1 => ⟨stdPiece (Meet.regQ f w) (Meet.aoH w .dsQ1Plus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + aP2 w), regSrc (regsAt w).2 .Q⟩
  | 2 => ⟨stdPiece (Meet.regQ f w) (Meet.aoH w .dsQ1Minus)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus)), regSrc (regsAt w).2 .Q⟩
  | 3 => ⟨stdPiece (Meet.regQ f w) (Meet.aoH w .dsQ1Minus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w), regSrc (regsAt w).2 .Q⟩
  | 4 => ⟨stdPiece (Meet.regP f w) (Meet.aoH w .p1Plus)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Plus)), regSrc (regsAt w).1 .P⟩
  | 5 => ⟨stdPiece (Meet.regP f w) (Meet.aoH w .p1Minus)
      (altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .p1Minus)), regSrc (regsAt w).1 .P⟩
  | _ => ⟨stdPiece (regJ f w) (altOff w (Meet.hc (W1Odd w) d))
      (altAff w (Meet.hc (W1Odd w) d)), regSrc (regsAt w).1 .J⟩

/-- Without the correction after a `3`, the leaves of the even alternate tile are its six
standard copies and the alternate parent. -/
theorem Meet.leaves_H_plain (f : Word → JSlice) (v : Word) (d : Digit)
    (hd : d ≠ Digit.three) :
    leaves f (v ++ [d]) .H = [Meet.hLeaf f (v ++ [d]) d 0, Meet.hLeaf f (v ++ [d]) d 1,
      Meet.hLeaf f (v ++ [d]) d 2, Meet.hLeaf f (v ++ [d]) d 3, Meet.hLeaf f (v ++ [d]) d 4,
      Meet.hLeaf f (v ++ [d]) d 5, Meet.hLeaf f (v ++ [d]) d 6] := by
  rcases d with _ | _ | _
  · cases ho : W1Odd (v ++ [Digit.one]) <;>
      simp [leaves, tileAltEvenPieces, expand, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff, ho,
        Meet.hLeaf, Meet.aoH] <;> rfl
  · cases ho : W1Odd (v ++ [Digit.two]) <;>
      simp [leaves, tileAltEvenPieces, expand, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff, ho,
        Meet.hLeaf, Meet.aoH] <;> rfl
  · exact absurd rfl hd

/-- The leaves of the even alternate tile without correction meet, when the word before the
last letter is not a base word. -/
theorem Meet.meet_H_plain {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w v : Word} {d : Digit}
    (hw : w = v ++ [d]) (hd : d ≠ Digit.three) (hv : ¬ Standard.IsBase v) :
    ∀ l ∈ leaves f w .H, ∀ l' ∈ leaves f w .H, Relation.ReflTransGen (LeavesMeet f w .H) l l' := by
  have hb : ¬ Standard.IsBase w := hw ▸ nonbase_snoc hv d
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  obtain ⟨⟨r1, g1⟩, ⟨r2, g2⟩⟩ := JointRot.regs_some v hv
  have h1v : (regsAt w).1 = some v := by
    rw [hw, WeakStepPaper.regsAt_snoc]
    cases d <;> simp_all [SurgicalWeak.regStep]
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  have hH := Meet.dom_regJ hf h1v
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨sa, sb⟩ := Meet.regP_periods g1
  obtain ⟨ta, tb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners r1 sa sb
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners r2 ta tb
  have hL : leaves f w .H = [Meet.hLeaf f w d 0, Meet.hLeaf f w d 1, Meet.hLeaf f w d 2,
      Meet.hLeaf f w d 3, Meet.hLeaf f w d 4, Meet.hLeaf f w d 5, Meet.hLeaf f w d 6] :=
    hw ▸ Meet.leaves_H_plain f v d hd
  have m : ∀ i, i < 7 → Meet.hLeaf f w d i ∈ leaves f w .H := fun i hi => by
    rw [hL]; exact Meet.mem7 (Meet.hLeaf f w d) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have oH := fun p c => omit_nonbase p h1v hv .J c
  refine Meet.meet_of_hub (Meet.hLeaf f w d 6) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases d with _ | _ | _
  · -- the last letter `1`
    cases hW : W1Odd v <;> have hW' := hW <;> simp only [W1Odd] at hW'
    · -- `W_1` even at `v`
      have c64 := altOdd_Q hv g2 (b := Meet.oP0 v .q1Plus)
        (by simp [AltPieces.oddQOffs]) (SQH _ SQY)
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoH w .p1Plus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP (PH _ P1) (by geo_eq hw hW hW') (oP _ _))
      have c65 := altOdd_Q hv g2 (b := Meet.oP0 v .q1Minus)
        (by simp [AltPieces.oddQOffs]) SQY
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoH w .p1Minus + ((1, 0) : Site))
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP P1 (by geo_eq hw hW hW') (oP _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoH w .p1Plus + vP1 w)
        (Meet.mem_sites_std hP PX (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoH w .p1Plus + (vP2 w + (1, 0)))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ Q1 (by geo_eq hw hW hW') (oQ _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - (vP2 w + (1, 0))))
        (Meet.mem_sites_std hP (PH _ PY) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ Q1) (by geo_eq hw hW hW') (oQ _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - vP1 w))
        (Meet.mem_sites_std hP (PH _ PX) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
    · -- `W_1` odd at `v`
      have c64 := altOdd_Q hv g2 (b := Meet.oP0 v .q1Plus)
        (by simp [AltPieces.oddQOffs]) SQ1
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoH w .p1Plus + (vP2 w + (1, 0)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
      have c65 := altOdd_Q hv g2 (b := Meet.oP0 v .q1Minus)
        (by simp [AltPieces.oddQOffs]) (SQH _ SQ1)
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - (vP2 w + (1, 0))))
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP (PH _ PY) (by geo_eq hw hW hW') (oP _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoH w .p1Plus + (0 : Site))
        (Meet.mem_sites_std hP P0 (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoH w .p1Plus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
        (Meet.mem_sites_std hP (PH _ P1) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ QY) (by geo_eq hw hW hW') (oQ _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoH w .p1Minus + ((1, 0) : Site))
        (Meet.mem_sites_std hP P1 (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ QY (by geo_eq hw hW hW') (oQ _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hP (PH _ P0) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ QX) (by geo_eq hw hW hW') (oQ _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
  · -- the last letter `2`
    cases hW : W1Odd v <;> have hW' := hW <;> simp only [W1Odd] at hW'
    · -- `W_1` even at `v`
      have c64 := Meet.altOdd_P hv g1 (b := Meet.oP0 v .dsP1Plus)
        (by simp [AltPieces.oddPOffs]) SPY
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoH w .p1Plus + (vP2 w + (1, 0)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
      have c65 := Meet.altOdd_P hv g1 (b := Meet.sP0 v + Meet.oP0 v .dsP1Minus)
        (by simp [AltPieces.oddPOffs]) SPX
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoH w .p1Minus + vP1 w)
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP PX (by geo_eq hw hW hW') (oP _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoH w .p1Plus + (0 : Site))
        (Meet.mem_sites_std hP P0 (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ QX (by geo_eq hw hW hW') (oQ _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoH w .p1Plus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
        (Meet.mem_sites_std hP (PH _ P1) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ QY) (by geo_eq hw hW hW') (oQ _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoH w .p1Minus + ((1, 0) : Site))
        (Meet.mem_sites_std hP P1 (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ QY (by geo_eq hw hW hW') (oQ _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hP (PH _ P0) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ QX) (by geo_eq hw hW hW') (oQ _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
    · -- `W_1` odd at `v`
      have c64 := Meet.altOdd_P hv g1 (b := Meet.oP0 v .dsP1Plus)
        (by simp [AltPieces.oddPOffs]) (SPH _ SP0)
      have e64 := Meet.edge (m 6 (by omega)) (m 4 (by omega))
        (Meet.aoH w .p1Plus + (vP1 w + vP2 w + (1, -1) - (0 : Site)))
        (Meet.mem_sites_std hH c64 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP (PH _ P0) (by geo_eq hw hW hW') (oP _ _))
      have c65 := Meet.altOdd_P hv g1 (b := Meet.sP0 v + Meet.oP0 v .dsP1Minus)
        (by simp [AltPieces.oddPOffs]) SP0
      have e65 := Meet.edge (m 6 (by omega)) (m 5 (by omega))
        (Meet.aoH w .p1Minus + (0 : Site))
        (Meet.mem_sites_std hH c65 (by geo_eq hw hW hW') (oH _ _))
        (Meet.mem_sites_std hP P0 (by geo_eq hw hW hW') (oP _ _))
      have e40 := Meet.edge (m 4 (by omega)) (m 0 (by omega))
        (Meet.aoH w .p1Plus + vP1 w)
        (Meet.mem_sites_std hP PX (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ Q0 (by geo_eq hw hW hW') (oQ _ _))
      have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega))
        (Meet.aoH w .p1Plus + (vP2 w + (1, 0)))
        (Meet.mem_sites_std hP PY (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ Q1 (by geo_eq hw hW hW') (oQ _ _))
      have e51 := Meet.edge (m 5 (by omega)) (m 1 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - (vP2 w + (1, 0))))
        (Meet.mem_sites_std hP (PH _ PY) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ Q1) (by geo_eq hw hW hW') (oQ _ _))
      have e53 := Meet.edge (m 5 (by omega)) (m 3 (by omega))
        (Meet.aoH w .p1Minus + (vP1 w + vP2 w + (1, -1) - vP1 w))
        (Meet.mem_sites_std hP (PH _ PX) (by geo_eq hw hW hW') (oP _ _))
        (Meet.mem_sites_std hQ (QH _ Q0) (by geo_eq hw hW hW') (oQ _ _))
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e64.trans e40
      · exact e65.trans e51
      · exact e64.trans e42
      · exact e65.trans e53
      · exact e64
      · exact e65
      · exact .refl
  · exact absurd rfl hd

end FLatticePaper.Section9.Ident
