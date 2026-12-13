import FLatticePaper.Section9.IdentLeaves
import FLatticePaper.Tiles.CommonExtensionWitness
import FLatticePaper.Tiles.StdHalfTurnCentre

/-! # The leaves of a tile decomposition meet: the standard tiles (the proof of Proposition 9.2)

The leaves of the decomposition of a tile odometer at a physical word that is not a base word are
joined by chains of leaves with a common site (`MeetStatement`). The common sites are corners of
the standard tiles: the origin, `1`, the periods `X`, `Y + 1` and their half-turns about the centre
`X + Y + (1,-1)` ("the standard corners `0, 1, X - i, X, Y + 1, X + Y - i`", the proof of Proposition 9.2). -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-! ### Chains of meeting leaves -/

private theorem leavesMeet_symm {f : Word → JSlice} {w : Word} {t : TileType} {l l' : Leaf}
    (h : LeavesMeet f w t l l') : LeavesMeet f w t l' l :=
  ⟨h.2.1, h.1, by rw [Set.inter_comm]; exact h.2.2⟩

theorem Meet.chain_symm {f : Word → JSlice} {w : Word} {t : TileType} {l l' : Leaf}
    (h : Relation.ReflTransGen (LeavesMeet f w t) l l') :
    Relation.ReflTransGen (LeavesMeet f w t) l' l :=
  by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (leavesMeet_symm hbc)).trans ih

/-- If every leaf is joined to one leaf `l₀`, any two leaves are joined. -/
theorem Meet.meet_of_hub {f : Word → JSlice} {w : Word} {t : TileType} (l₀ : Leaf)
    (h : ∀ l ∈ leaves f w t, Relation.ReflTransGen (LeavesMeet f w t) l₀ l) :
    ∀ l ∈ leaves f w t, ∀ l' ∈ leaves f w t, Relation.ReflTransGen (LeavesMeet f w t) l l' :=
  fun l hl l' hl' => (Meet.chain_symm (h l hl)).trans (h l' hl')

/-- Two leaves with a common site are joined. -/
theorem Meet.edge {f : Word → JSlice} {w : Word} {t : TileType} {l l' : Leaf}
    (hl : l ∈ leaves f w t) (hl' : l' ∈ leaves f w t) (x : Site) (hx : x ∈ l.sites)
    (hx' : x ∈ l'.sites) : Relation.ReflTransGen (LeavesMeet f w t) l l' :=
  Relation.ReflTransGen.single ⟨hl, hl', x, hx, hx'⟩

/-! ### Sites of a plain leaf -/

/-- A site of a leaf with no exceptional point: its offset preimage lies in the domain and off
the omissions of the source. -/
theorem Meet.mem_sites_std {o : PartialOdometer} {off aff : Site}
    {src : Option (Word × TileType)} {T : Finset Site} (hdom : o.dom = T) {x c : Site}
    (hc : c ∈ T) (hx : x - off = c) (hom : c ∉ (Leaf.mk (stdPiece o off aff) src).omit) :
    x ∈ (Leaf.mk (stdPiece o off aff) src).sites := by
  refine ⟨?_, by simp [stdPiece], by simpa [stdPiece, hx] using hom⟩
  simp only [Piece.placed, stdPiece, Finset.mem_image]
  exact ⟨c, hdom ▸ hc, by rw [← hx]; abel⟩

/-- The omissions of a standard source are empty. -/
theorem Meet.omit_std (p : JointFamily.Piece) (r : Option Word) (t : TileType)
    (ht : t = .P ∨ t = .Q) (c : Site) : c ∉ (Leaf.mk p (regSrc r t)).omit := by
  rcases ht with rfl | rfl <;> cases r <;>
    simp [Leaf.omit, regSrc, baseOmit, baseOmitListed]

/-! ### The domains of the register copies -/

theorem Meet.dom_tOdd {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) :
    (f u).tOdd.dom = Standard.oddTile u := by
  obtain ⟨-, -, -, -, -, -, -, -, hd1, -, -, -⟩ := (hf u).1.2.2.1
  rw [hd1]
  rfl

theorem Meet.dom_tEven {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) (u : Word) :
    (f u).tEven.dom = Standard.evenTile u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd2, -, -⟩ := (hf u).1.2.2.1
  rw [hd2]
  rfl

/-- The odd register copy of a word with an odd register `u` lives on the odd tile of `u`. -/
theorem Meet.dom_regP {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w u : Word}
    (hu : (regsAt w).1 = some u) :
    (regOdo JointFamilyPaper.paperJointData.S (fun v => (below f w v).tOdd)
      (fun v => (below f w v).tEven) (regsAt w).1 true).dom = Standard.oddTile u := by
  rw [hu]
  simp only [regOdo]
  rw [JointRot.below_of_lt f w u (JointInduction.regsAt_lt w u (Or.inl hu))]
  exact Meet.dom_tOdd hf u

/-- The even register copy lives on the even tile of the even register. -/
theorem Meet.dom_regQ {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w u : Word}
    (hu : (regsAt w).2 = some u) :
    (regOdo JointFamilyPaper.paperJointData.S (fun v => (below f w v).tOdd)
      (fun v => (below f w v).tEven) (regsAt w).2 false).dom = Standard.evenTile u := by
  rw [hu]
  simp only [regOdo]
  rw [JointRot.below_of_lt f w u (JointInduction.regsAt_lt w u (Or.inr hu))]
  exact Meet.dom_tEven hf u

/-! ### The standard corners -/

/-- The corners of the odd standard tile of `u` in the periods `a, b` of its fraction: `0`, `1`,
`a`, `b + 1` and their half-turns about `a + b + (1,-1)`. -/
theorem Meet.odd_corners (u : Word) {a b : Site} (ha : texV1Odd (fracOdd u) = a)
    (hb : texV2 (fracOdd u) = b) :
    (0 : Site) ∈ Standard.oddTile u ∧ ((1, 0) : Site) ∈ Standard.oddTile u ∧
      a ∈ Standard.oddTile u ∧ b + (1, 0) ∈ Standard.oddTile u ∧
      ∀ z ∈ Standard.oddTile u, a + b + (1, -1) - z ∈ Standard.oddTile u := by
  subst ha hb
  refine ⟨CommonExtWitness.zero_mem_oddTile u, CommonExtWitness.one_zero_mem_oddTile u,
    CommonExtWitness.texV1_mem_oddTile u, CommonExtWitness.vtwo_mem_oddTile u, fun z hz => ?_⟩
  have h := MarksIn.halfTurn_oddTile u z hz
  rw [SiteStrings.halfTurn, StdHalfTurnCentre.stdCentre_odd] at h
  exact h

/-- The corners of the even standard tile. -/
theorem Meet.even_corners (u : Word) {a b : Site} (ha : texV1Even (fracEven u) = a)
    (hb : texV2 (fracEven u) = b) :
    (0 : Site) ∈ Standard.evenTile u ∧ ((1, 0) : Site) ∈ Standard.evenTile u ∧
      a ∈ Standard.evenTile u ∧ b + (1, 0) ∈ Standard.evenTile u ∧
      ∀ z ∈ Standard.evenTile u, a + b + (1, -1) - z ∈ Standard.evenTile u := by
  subst ha hb
  refine ⟨CommonExtWitness.zero_mem_evenTile u, CommonExtWitness.one_zero_mem_evenTile u,
    CommonExtWitness.texV1_mem_evenTile u, CommonExtWitness.vtwo_mem_evenTile u, fun z hz => ?_⟩
  have h := MarksIn.halfTurn_evenTile u z hz
  rw [SiteStrings.halfTurn, StdHalfTurnCentre.stdCentre_even] at h
  exact h

/-- The periods of the odd register tile are those of the odd parent. -/
theorem Meet.regP_periods {w u : Word} (hu : (regsAt w).1 = some u) :
    texV1Odd (fracOdd u) = vP1 w ∧ texV2 (fracOdd u) = vP2 w := by
  have h := (JointRot.parents_of_regs w).1 u hu
  exact ⟨by simp [vP1, fracOdd, h], by simp [vP2, fracOdd, h]⟩

/-- The periods of the even register tile are those of the even parent. -/
theorem Meet.regQ_periods {w u : Word} (hu : (regsAt w).2 = some u) :
    texV1Even (fracEven u) = vQ1 w ∧ texV2 (fracEven u) = vQ2 w := by
  have h := (JointRot.parents_of_regs w).2 u hu
  exact ⟨by simp [vQ1, fracEven, h], by simp [vQ2, fracEven, h]⟩

/-- The vector identities of the corners: both coordinates by `ring`. -/
local macro "corner_eq " h:ident : tactic =>
  `(tactic| (ext <;> simp only [$h:ident, p0Off, q0Off, offsetP0, offsetQ0, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Bool.false_eq_true,
    if_true, if_false] <;> ring))

/-! ### The odd standard tile without correction -/

/-- The register copies of the odd standard tile of `w`. -/
abbrev Meet.regP (f : Word → JSlice) (w : Word) : PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (regsAt w).1 true

abbrev Meet.regQ (f : Word → JSlice) (w : Word) : PartialOdometer :=
  regOdo JointFamilyPaper.paperJointData.S (fun u => (below f w u).tOdd)
    (fun u => (below f w u).tEven) (regsAt w).2 false

/-- The six copies of the odd standard tile. -/
abbrev Meet.pLeaf (f : Word → JSlice) (w : Word) : ℕ → Leaf
  | 0 => ⟨stdPiece (Meet.regP f w) (p0Off w .p1Plus) (p0Aff w .p1Plus), regSrc (regsAt w).1 .P⟩
  | 1 => ⟨stdPiece (Meet.regP f w) (p0Off w .p1Minus) (p0Aff w .p1Minus), regSrc (regsAt w).1 .P⟩
  | 2 => ⟨stdPiece (Meet.regQ f w) (p0Off w .q1DPlus) (p0Aff w .q1DPlus), regSrc (regsAt w).2 .Q⟩
  | 3 => ⟨stdPiece (Meet.regQ f w) (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus),
      regSrc (regsAt w).2 .Q⟩
  | 4 => ⟨stdPiece (Meet.regQ f w) (p0Off w .q1DMinus) (p0Aff w .q1DMinus), regSrc (regsAt w).2 .Q⟩
  | _ => ⟨stdPiece (Meet.regQ f w) (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus),
      regSrc (regsAt w).2 .Q⟩

/-- Without the correction after a `3`, the leaves of the odd standard tile are its six
copies. -/
private theorem leaves_P_plain (f : Word → JSlice) (w : Word)
    (hc : w.getLast? ≠ some Digit.three) :
    leaves f w .P = [Meet.pLeaf f w 0, Meet.pLeaf f w 1, Meet.pLeaf f w 2, Meet.pLeaf f w 3,
      Meet.pLeaf f w 4, Meet.pLeaf f w 5] := by
  have h : decide (w.getLast? = some Digit.three) = false := by simpa using hc
  simp [leaves, tileOddPieces, expand, h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Membership in a list of six by position. -/
private theorem mem6 {α : Type} (a : ℕ → α) (i : ℕ) (hi : i < 6) :
    a i ∈ [a 0, a 1, a 2, a 3, a 4, a 5] := by
  interval_cases i <;> simp

/-- The leaves of the odd standard tile without correction meet. -/
theorem Meet.meet_P_plain {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hb : ¬ Standard.IsBase w)
    (hc : w.getLast? ≠ some Digit.three) :
    ∀ l ∈ leaves f w .P, ∀ l' ∈ leaves f w .P, Relation.ReflTransGen (LeavesMeet f w .P) l l' := by
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have hL := leaves_P_plain f w hc
  have m : ∀ i, i < 6 → Meet.pLeaf f w i ∈ leaves f w .P := fun i hi => by
    rw [hL]; exact mem6 (Meet.pLeaf f w) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  refine Meet.meet_of_hub (Meet.pLeaf f w 0) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  cases ho : W1Odd w
  · -- `W_1` even: 0 - 3 - 2 - 1 - 4 - 5
    have e03 := Meet.edge (m 0 (by omega)) (m 3 (by omega)) (vQ1 w + vQ1 w)
      (Meet.mem_sites_std hP P0 (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
    have e32 := Meet.edge (m 3 (by omega)) (m 2 (by omega)) (vQ1 w)
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
    have e21 := Meet.edge (m 2 (by omega)) (m 1 (by omega)) (vQ2 w + (1, 0))
      (Meet.mem_sites_std hQ QY (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    have e14 := Meet.edge (m 1 (by omega)) (m 4 (by omega)) (vQ2 w + (vP1 w + vP2 w + (1, -1)))
      (Meet.mem_sites_std hP (PH _ P0) (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ (QH _ QX) (by corner_eq ho) (oQ _ _))
    have e45 := Meet.edge (m 4 (by omega)) (m 5 (by omega)) (vP1 w + vP2 w + vQ1 w)
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact e03.trans (e32.trans e21)
    · exact e03.trans e32
    · exact e03
    · exact e03.trans (e32.trans (e21.trans e14))
    · exact e03.trans (e32.trans (e21.trans (e14.trans e45)))
  · -- `W_1` odd: 0 - 2 - 3 - 1 and 0 - 4 - 5
    have e02 := Meet.edge (m 0 (by omega)) (m 2 (by omega)) (vP1 w)
      (Meet.mem_sites_std hP PX (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
    have e23 := Meet.edge (m 2 (by omega)) (m 3 (by omega)) (vP1 w + vQ1 w)
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
    have e31 :=
        Meet.edge (m 3 (by omega)) (m 1 (by omega)) (vQ1 w + vQ1 w + vQ2 w + vP1 w + (0, -1))
      (Meet.mem_sites_std hQ (QH _ Q1) (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hP (PH _ PY) (by corner_eq ho) (oP _ _))
    have e04 := Meet.edge (m 0 (by omega)) (m 4 (by omega)) (vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ Q1 (by corner_eq ho) (oQ _ _))
    have e45 := Meet.edge (m 4 (by omega)) (m 5 (by omega)) (vP2 w + vQ1 w)
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact e02.trans (e23.trans e31)
    · exact e02
    · exact e02.trans e23
    · exact e04
    · exact e04.trans e45

/-! ### The even standard tile without correction -/

/-- The six copies of the even standard tile. -/
abbrev Meet.qLeaf (f : Word → JSlice) (w : Word) : ℕ → Leaf
  | 0 => ⟨stdPiece (Meet.regP f w) (q0Off w .p1DPlus) (q0Aff w .p1DPlus), regSrc (regsAt w).1 .P⟩
  | 1 => ⟨stdPiece (Meet.regP f w) (q0Off w .p1DPlus + vP2 w) (q0Aff w .p1DPlus + aP2 w),
      regSrc (regsAt w).1 .P⟩
  | 2 => ⟨stdPiece (Meet.regP f w) (q0Off w .p1DMinus) (q0Aff w .p1DMinus), regSrc (regsAt w).1 .P⟩
  | 3 => ⟨stdPiece (Meet.regP f w) (q0Off w .p1DMinus + vP2 w) (q0Aff w .p1DMinus + aP2 w),
      regSrc (regsAt w).1 .P⟩
  | 4 => ⟨stdPiece (Meet.regQ f w) (q0Off w .q1Plus) (q0Aff w .q1Plus), regSrc (regsAt w).2 .Q⟩
  | _ => ⟨stdPiece (Meet.regQ f w) (q0Off w .q1Minus) (q0Aff w .q1Minus), regSrc (regsAt w).2 .Q⟩

/-- Without the correction after a `2`, the leaves of the even standard tile are its six
copies. -/
private theorem leaves_Q_plain (f : Word → JSlice) (w : Word)
    (hc : w.getLast? ≠ some Digit.two) :
    leaves f w .Q = [Meet.qLeaf f w 0, Meet.qLeaf f w 1, Meet.qLeaf f w 2, Meet.qLeaf f w 3,
      Meet.qLeaf f w 4, Meet.qLeaf f w 5] := by
  have h : decide (w.getLast? = some Digit.two) = false := by simpa using hc
  simp [leaves, tileEvenPieces, expand, h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The leaves of the even standard tile without correction meet. -/
theorem Meet.meet_Q_plain {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {w : Word} (hb : ¬ Standard.IsBase w)
    (hc : w.getLast? ≠ some Digit.two) :
    ∀ l ∈ leaves f w .Q, ∀ l' ∈ leaves f w .Q, Relation.ReflTransGen (LeavesMeet f w .Q) l l' := by
  obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := JointRot.regs_some w hb
  have hP := Meet.dom_regP hf h1
  have hQ := Meet.dom_regQ hf h2
  obtain ⟨pa, pb⟩ := Meet.regP_periods h1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods h2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners u1 pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have hL := leaves_Q_plain f w hc
  have m : ∀ i, i < 6 → Meet.qLeaf f w i ∈ leaves f w .Q := fun i hi => by
    rw [hL]; exact mem6 (Meet.qLeaf f w) i hi
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  refine Meet.meet_of_hub (Meet.qLeaf f w 0) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  cases ho : W1Odd w
  · -- `W_1` even: 0 - 1 - 5 and 0 - 4 - 2 - 3
    have e01 := Meet.edge (m 0 (by omega)) (m 1 (by omega)) (vQ1 w + vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    have e15 := Meet.edge (m 1 (by omega)) (m 5 (by omega))
      (vQ1 w + vP2 w + vP1 w + vP2 w + (0, -1))
      (Meet.mem_sites_std hP (PH _ P1) (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ (QH _ QY) (by corner_eq ho) (oQ _ _))
    have e04 := Meet.edge (m 0 (by omega)) (m 4 (by omega)) (vQ1 w)
      (Meet.mem_sites_std hP P0 (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ QX (by corner_eq ho) (oQ _ _))
    have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega)) (vQ2 w + (1, 0))
      (Meet.mem_sites_std hQ QY (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    have e23 := Meet.edge (m 2 (by omega)) (m 3 (by omega)) (vQ2 w + vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact e01
    · exact e04.trans e42
    · exact e04.trans (e42.trans e23)
    · exact e04
    · exact e01.trans e15
  · -- `W_1` odd: 0 - 1 - 5 and 0 - 4 - 2 - 3
    have e01 := Meet.edge (m 0 (by omega)) (m 1 (by omega)) (vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    have e15 := Meet.edge (m 1 (by omega)) (m 5 (by omega)) (vP2 w + vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ Q1 (by corner_eq ho) (oQ _ _))
    have e04 := Meet.edge (m 0 (by omega)) (m 4 (by omega)) (vP1 w)
      (Meet.mem_sites_std hP PX (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hQ Q0 (by corner_eq ho) (oQ _ _))
    have e42 := Meet.edge (m 4 (by omega)) (m 2 (by omega)) (vQ1 w + vQ2 w + vP1 w + (0, -1))
      (Meet.mem_sites_std hQ (QH _ Q1) (by corner_eq ho) (oQ _ _))
      (Meet.mem_sites_std hP (PH _ PY) (by corner_eq ho) (oP _ _))
    have e23 := Meet.edge (m 2 (by omega)) (m 3 (by omega)) (vQ1 w + vQ2 w + vP2 w + (1, 0))
      (Meet.mem_sites_std hP PY (by corner_eq ho) (oP _ _))
      (Meet.mem_sites_std hP P1 (by corner_eq ho) (oP _ _))
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact e01
    · exact e04.trans e42
    · exact e04.trans (e42.trans e23)
    · exact e04
    · exact e01.trans e15

end FLatticePaper.Section9.Ident
