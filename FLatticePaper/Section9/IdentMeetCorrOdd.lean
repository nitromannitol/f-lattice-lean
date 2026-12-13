import FLatticePaper.Section9.IdentMeetCorrCore

/-! # The leaves of a corrected tile decomposition meet: after a letter `2` (the proof of Proposition 9.2)

After a letter `2` the even standard tile `Q` and the odd alternate tile `J` have two copies
replaced by the odd L-corrections `o^{L,∓}` of the word before the letter. Each L-correction is
joined inside (stems, bridge, heads), the copies of the same half meet at standard corners, the
first stem of each L-correction meets a copy of its half, and the last head of the `-`
correction meets the first head of the `+` correction. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-- The offset of the copy of the even standard tile replaced by `o^{L,-}`. -/
abbrev Meet.qSm (w : Word) : Site := q0Off w .p1DPlus + vP2 w

/-- Its affine factor. -/
abbrev Meet.qAm (w : Word) : Site := q0Aff w .p1DPlus + aP2 w

/-- The offset of the copy replaced by `o^{L,+}`. -/
abbrev Meet.qSp (w : Word) : Site := q0Off w .p1DMinus

/-- Its affine factor. -/
abbrev Meet.qAp (w : Word) : Site := q0Aff w .p1DMinus

/-- The leaves of the even standard tile after a letter `2`. -/
theorem Meet.leaves_Q_corr (f : Word → JSlice) (w : Word) (hc : w.getLast? = some Digit.two) :
    leaves f w .Q = [Meet.qLeaf f w 0] ++
      (oddLLeaves f w.dropLast false false).map (Meet.cmp (Meet.qSm w) (Meet.qAm w)) ++
      (oddLLeaves f w.dropLast true false).map (Meet.cmp (Meet.qSp w) (Meet.qAp w)) ++
      [Meet.qLeaf f w 3, Meet.qLeaf f w 4, Meet.qLeaf f w 5] := by
  have h : decide (w.getLast? = some Digit.two) = true := by simpa using hc
  simp [leaves, tileEvenPieces, expand, h]
  exact ⟨rfl, rfl⟩

/-- The offset of the copy of the odd alternate tile replaced by `o^{L,-}`. -/
abbrev Meet.jSm (w : Word) : Site :=
  altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus) + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1

/-- Its affine factor. -/
abbrev Meet.jAm (w : Word) : Site := altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Plus) + aP2 w

/-- The offset of the copy replaced by `o^{L,+}`. -/
abbrev Meet.jSp (w : Word) : Site := altOff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus)

/-- Its affine factor. -/
abbrev Meet.jAp (w : Word) : Site := altAff w (SurgicalAlt.altP0Coeff (W1Odd w) .dsP1Minus)

/-- The leaves of the odd alternate tile after a letter `2`. -/
theorem Meet.leaves_J_corr (f : Word → JSlice) (w : Word) (hc : w.getLast? = some Digit.two) :
    leaves f w .J = [Meet.jLeaf f w 0] ++
      (oddLLeaves f w.dropLast false true).map (Meet.cmp (Meet.jSm w) (Meet.jAm w)) ++
      (oddLLeaves f w.dropLast true true).map (Meet.cmp (Meet.jSp w) (Meet.jAp w)) ++
      [Meet.jLeaf f w 3, Meet.jLeaf f w 4, Meet.jLeaf f w 5] := by
  have h : decide (w.getLast? = some Digit.two) = true := by simpa using hc
  simp [leaves, tileAltOddPieces, expand, h, hc, SurgicalAlt.altTypeOf, SurgicalAlt.altQ1Coeff]
  exact ⟨rfl, rfl⟩

/-- The vector identities of a tile after the letters `d 2^(k+1)`: every vector in the parents of
the prefix, both coordinates by `ring`. -/
local macro "qgeo " hw:ident hv:ident ep:ident ek:ident hW:ident : tactic =>
  `(tactic| (ext <;> simp only [$hw:ident, $hv:ident, $ep:ident, $ek:ident, $hW:ident, q0Off,
      offsetQ0, p0Off, offsetP0, Meet.jSm, Meet.jSp, Meet.aoJ, SurgicalAlt.altP0Coeff, altShifts,
    oddLInitOff, altOff, Meet.qSm, Meet.qSp, SurgicalAlt.coeffOff, oddKCoeff, Meet.oCB, Meet.oHC,
        Meet.nh,
    LCorrections.oddBridgeShift, Meet.W1Odd_rep2, ConnectedAltL.W1Odd_snoc_two, vP1, vP2, vQ1, vQ2,
    texV1Odd, texV1Even, texV2, parentsAt_append_singleton, Meet.parentsAt_rep2, Parents.step,
    Parents.current, Parents.combine, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg,
    Prod.snd_neg, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, mul_zero, mul_one,
    zero_add, add_zero, zero_smul, add_tsub_cancel_right] <;> push_cast <;> ring))

/-- The leaves of the even standard tile after the letters `2^(k+1)` meet, when the prefix
before the trailing `2`s has both registers and the even alternate tile of its even register
contains its period `X` off its omissions. -/
theorem Meet.meet_Q_corr_gen {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {pre : Word} {k : ℕ}
    (hpre : pre.getLast? ≠ some Digit.two) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    (hX : texV1Even (fracEven u2) ∈
      SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u2)
    (hO0 : (0 : Site) ∉ baseOmit u2 .H) (hOX : texV1Even (fracEven u2) ∉ baseOmit u2 .H)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.two) (hw : w = v ++ [Digit.two]) :
    ∀ l ∈ leaves f w .Q, ∀ l' ∈ leaves f w .Q, Relation.ReflTransGen (LeavesMeet f w .Q) l l' := by
  -- the words and the registers
  have hvw : w.dropLast = v := by simp [hw]
  have ep : stripTrailing Digit.two (pre ++ List.replicate k Digit.two) = pre :=
    Meet.stripTrailing_rep pre _ hpre k
  have ek : trailingCount Digit.two (pre ++ List.replicate k Digit.two) = k :=
    Meet.trailingCount_rep pre _ hpre k
  have ep' : Meet.oPre v = pre := hv ▸ ep
  have ek' : Meet.oK v = k := hv ▸ ek
  have hrep : ∀ m : ℕ, (regsAt (pre ++ List.replicate m Digit.two)).2 = (regsAt pre).2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, Meet.regsAt_snoc_two_snd, ih]
  have g1 : (regsAt w).1 = some v := by
    rw [hw, JointRot.regsAt_append_singleton]; rfl
  have g2 : (regsAt w).2 = some u2 := by
    rw [hw, Meet.regsAt_snoc_two_snd, hv, hrep, h2]
  have h1' : (regsAt (Meet.oPre v)).1 = some u1 := by rw [ep']; exact h1
  have h2' : (regsAt (Meet.oPre v)).2 = some u2 := by rw [ep']; exact h2
  have htr : Meet.oTriple v = false := Meet.not_triple h1'
  -- the leaves
  have hc : w.getLast? = some Digit.two := by simp [hw]
  have hL := Meet.leaves_Q_corr f w hc
  rw [hvw, Meet.oddLLeaves_eq, Meet.oddLLeaves_eq] at hL
  have mq : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Meet.qLeaf f w i ∈ leaves f w .Q := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.oddLList f v false false, Meet.cmp (Meet.qSm w) (Meet.qAm w) l ∈
      leaves f w .Q := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.oddLList f v true false, Meet.cmp (Meet.qSp w) (Meet.qAp w) l ∈
      leaves f w .Q := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sm, bm, hm, lm⟩ := Meet.oddL_block hf false false (Meet.qSm w)
      (Meet.qAm w) h1' h2' hX hO0 hOX hm1
  obtain ⟨sp, bp, hp, -⟩ :=
      Meet.oddL_block hf true false (Meet.qSp w) (Meet.qAp w) h1' h2' hX hO0 hOX hm2
  -- the corners
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.oStem_dom hf h2'
  have dB := Meet.oBridge_dom hf h1'
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨spa, spb⟩ := Meet.regP_periods h1'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners u2 sqa sqb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners u1 spa spb
  have H0 := Meet.oHead_zero hf h2'
  have HX : vQ1 (Meet.oPre v) ∈ (Meet.oHead f v).dom := by
    rw [Meet.oHead_dom hf h2', ← sqa]; exact hX
  rw [sqa] at hOX
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.oddLList f v plus false, Meet.cmp s sa l ∈ leaves f w .Q) →
      Meet.cmp s sa (Meet.oStemL f v plus 0) ∈ leaves f w .Q :=
    fun plus s sa h => h _ (Meet.mem_oddLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB1 : Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oBridgeL f v false) ∈ leaves f w .Q :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have mHl : Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oHeadL f v false (2 * Meet.oK v)) ∈
      leaves f w .Q :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh]; omega, rfl⟩)))
  have mH0 : Meet.cmp (Meet.qSp w) (Meet.qAp w) (Meet.oHeadL f v true 0) ∈ leaves f w .Q :=
    hm2 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh]; omega, rfl⟩)))
  -- the edges between the copies and the L-corrections
  have key : Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.qLeaf f w 0) (Meet.qLeaf f w 4) ∧
      Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.qLeaf f w 4)
        (Meet.cmp (Meet.qSp w) (Meet.qAp w) (Meet.oStemL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.qLeaf f w 3) (Meet.qLeaf f w 5) ∧
      Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.cmp (Meet.qSm w) (Meet.qAm w)
          (Meet.oStemL f v false 0))
        (Meet.qLeaf f w 5) ∧
      Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.cmp (Meet.qSm w) (Meet.qAm w)
          (Meet.oBridgeL f v false))
        (Meet.qLeaf f w 0) ∧
      Relation.ReflTransGen (LeavesMeet f w .Q)
        (Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oHeadL f v false (2 * Meet.oK v)))
        (Meet.cmp (Meet.qSp w) (Meet.qAp w) (Meet.oHeadL f v true 0)) := by
    cases hW : W1Odd pre
    · refine ⟨Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (q0Off w .p1DPlus + 0)
          (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
          (Meet.mem_sites_std hQ QX (by qgeo hw hv ep ek hW) (oQ _ _)), ?_, ?_, ?_, ?_, ?_⟩
      · exact Meet.edge (mq 4 (by omega)) (mS true (Meet.qSp w) (Meet.qAp w) hm2) (q0Off w .q1Plus +
          (vQ2 w + (1, 0)))
          (Meet.mem_sites_std hQ QY (by abel) (oQ _ _)) (Meet.oStem_site dS SQ1
              (by qgeo hw hv ep ek hW))
      · exact Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
          (q0Off w .p1DMinus + vP2 w + (vP1 w + vP2 w + (1, -1) - 0))
          (Meet.mem_sites_std hP (PH _ P0) (by abel) (oP _ _))
          (Meet.mem_sites_std hQ (QH _ QX) (by qgeo hw hv ep ek hW) (oQ _ _))
      · exact Meet.edge (mS false (Meet.qSm w) (Meet.qAm w) hm1) (mq 5 (by omega))
          (q0Off w .q1Minus +
          ((1, 0) : Site))
          (Meet.oStem_site dS SQY (by qgeo hw hv ep ek hW)) (Meet.mem_sites_std hQ Q1 (by abel)
              (oQ _ _))
      · exact Meet.edge mB1 (mq 0 (by omega))
          (q0Off w .p1DPlus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
          (Meet.oBridge_site dB (SPH _ SPY) (by rw [htr]; qgeo hw hv ep ek hW))
          (Meet.mem_sites_std hP (PH _ P1) (by abel) (oP _ _))
      · exact Meet.edge mHl mH0 _ (Meet.oHead_site h2' htr H0 hO0 rfl)
          (Meet.oHead_site h2' htr HX hOX (by qgeo hw hv ep ek hW))
    · refine ⟨Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (q0Off w .p1DPlus + vP1 w)
          (Meet.mem_sites_std hP PX (by abel) (oP _ _))
          (Meet.mem_sites_std hQ Q0 (by qgeo hw hv ep ek hW) (oQ _ _)), ?_, ?_, ?_, ?_, ?_⟩
      · exact Meet.edge (mq 4 (by omega)) (mS true (Meet.qSp w) (Meet.qAp w) hm2) (q0Off w .q1Plus +
          (vQ2 w + (1, 0)))
          (Meet.mem_sites_std hQ QY (by abel) (oQ _ _)) (Meet.oStem_site dS SQ1
              (by qgeo hw hv ep ek hW))
      · exact Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
          (q0Off w .p1DMinus + vP2 w + (vP1 w + vP2 w + (1, -1) - vP1 w))
          (Meet.mem_sites_std hP (PH _ PX) (by abel) (oP _ _))
          (Meet.mem_sites_std hQ (QH _ Q0) (by qgeo hw hv ep ek hW) (oQ _ _))
      · exact Meet.edge (mS false (Meet.qSm w) (Meet.qAm w) hm1) (mq 5 (by omega))
          (q0Off w .q1Minus +
          ((1, 0) : Site))
          (Meet.oStem_site dS SQY (by qgeo hw hv ep ek hW)) (Meet.mem_sites_std hQ Q1 (by abel)
              (oQ _ _))
      · exact Meet.edge mB1 (mq 0 (by omega)) (q0Off w .p1DPlus + (vP2 w + (1, 0)))
          (Meet.oBridge_site dB SP1 (by rw [htr]; qgeo hw hv ep ek hW))
          (Meet.mem_sites_std hP PY (by abel) (oP _ _))
      · exact Meet.edge mHl mH0 _ (Meet.oHead_site h2' htr HX hOX rfl)
          (Meet.oHead_site h2' htr H0 hO0 (by qgeo hw hv ep ek hW))
  obtain ⟨e04, e4p, e35, em5, eb0, ehh⟩ := key
  -- every leaf is joined to the first copy
  have toM : Relation.ReflTransGen (LeavesMeet f w .Q) (Meet.qLeaf f w 0)
      (Meet.cmp (Meet.qSm w) (Meet.qAm w) (Meet.oStemL f v false 0)) := (Meet.chain_symm eb0).trans
          (Meet.chain_symm bm)
  refine Meet.meet_of_hub (Meet.qLeaf f w 0) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (((rfl | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩) | (rfl | rfl | rfl))
  · exact .refl
  · rcases Meet.mem_oddLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toM.trans (sm j hj)
    · exact toM.trans bm
    · exact toM.trans ((lm rfl).trans (hm i hi))
  · rcases Meet.mem_oddLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e04.trans (e4p.trans (sp j hj))
    · exact e04.trans (e4p.trans bp)
    · exact toM.trans
        ((lm rfl).trans ((hm _ (by simp [Meet.nh]; omega)).trans (ehh.trans (hp i hi))))
  · exact (toM.trans em5).trans (Meet.chain_symm e35)
  · exact e04
  · exact toM.trans em5

/-- The leaves of the odd alternate tile after the letters `2^(k+1)` meet, when the prefix
before the trailing `2`s has both registers and the even alternate tile of its even register
contains its period `X` and the half-turns of `0, X` off its omissions. -/
theorem Meet.meet_J_corr_gen {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {pre : Word} {k : ℕ}
    (hpre : pre.getLast? ≠ some Digit.two) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    (hX : texV1Even (fracEven u2) ∈
      SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles u2)
    (hO0 : (0 : Site) ∉ baseOmit u2 .H) (hOX : texV1Even (fracEven u2) ∉ baseOmit u2 .H)
    (hOD0 : altD u2 false - 0 ∉ baseOmit u2 .H)
    (hODX : altD u2 false - texV1Even (fracEven u2) ∉ baseOmit u2 .H)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.two) (hw : w = v ++ [Digit.two]) :
    ∀ l ∈ leaves f w .J, ∀ l' ∈ leaves f w .J, Relation.ReflTransGen (LeavesMeet f w .J) l l' := by
  -- the words and the registers
  have hvw : w.dropLast = v := by simp [hw]
  have ep : stripTrailing Digit.two (pre ++ List.replicate k Digit.two) = pre :=
    Meet.stripTrailing_rep pre _ hpre k
  have ek : trailingCount Digit.two (pre ++ List.replicate k Digit.two) = k :=
    Meet.trailingCount_rep pre _ hpre k
  have ep' : Meet.oPre v = pre := hv ▸ ep
  have hrep : ∀ m : ℕ, (regsAt (pre ++ List.replicate m Digit.two)).2 = (regsAt pre).2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, Meet.regsAt_snoc_two_snd, ih]
  have g1 : (regsAt w).1 = some v := by
    rw [hw, JointRot.regsAt_append_singleton]; rfl
  have g2 : (regsAt w).2 = some u2 := by
    rw [hw, Meet.regsAt_snoc_two_snd, hv, hrep, h2]
  have h1' : (regsAt (Meet.oPre v)).1 = some u1 := by rw [ep']; exact h1
  have h2' : (regsAt (Meet.oPre v)).2 = some u2 := by rw [ep']; exact h2
  have htr : Meet.oTriple v = false := Meet.not_triple h1'
  -- the leaves
  have hc : w.getLast? = some Digit.two := by simp [hw]
  have hL := Meet.leaves_J_corr f w hc
  rw [hvw, Meet.oddLLeaves_eq, Meet.oddLLeaves_eq] at hL
  have mq : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 → Meet.jLeaf f w i ∈ leaves f w .J := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.oddLList f v false true, Meet.cmp (Meet.jSm w) (Meet.jAm w) l ∈
      leaves f w .J := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.oddLList f v true true, Meet.cmp (Meet.jSp w) (Meet.jAp w) l ∈
      leaves f w .J := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sm, bm, hm, lm⟩ :=
    Meet.oddL_block hf false true (Meet.jSm w) (Meet.jAm w) h1' h2' hX hO0 hOX hm1
  obtain ⟨sp, bp, hp, -⟩ :=
      Meet.oddL_block hf true true (Meet.jSp w) (Meet.jAp w) h1' h2' hX hO0 hOX hm2
  -- the corners
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners u2 qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.oStem_dom hf h2'
  have dB := Meet.oBridge_dom hf h1'
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨spa, spb⟩ := Meet.regP_periods h1'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners u2 sqa sqb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners u1 spa spb
  have H0 := Meet.oHead_zero hf h2'
  have HX : vQ1 (Meet.oPre v) ∈ (Meet.oHead f v).dom := by
    rw [Meet.oHead_dom hf h2', ← sqa]; exact hX
  have HD0 := Meet.oHead_turn hf h2' H0
  have HDX := Meet.oHead_turn hf h2' HX
  rw [sqa] at hOX hODX
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.oddLList f v plus true, Meet.cmp s sa l ∈ leaves f w .J) →
      Meet.cmp s sa (Meet.oStemL f v plus 0) ∈ leaves f w .J :=
    fun plus s sa h => h _ (Meet.mem_oddLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB2 : Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oBridgeL f v true) ∈ leaves f w .J :=
    hm2 _ (Meet.mem_oddLList.2 (Or.inr (Or.inl rfl)))
  have mHl : Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oHeadL f v false (2 * Meet.oK v + 1)) ∈
      leaves f w .J :=
    hm1 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh]; omega, rfl⟩)))
  have mH0 : Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oHeadL f v true 0) ∈ leaves f w .J :=
    hm2 _ (Meet.mem_oddLList.2 (Or.inr (Or.inr ⟨_, by simp [Meet.nh], rfl⟩)))
  -- the edges between the copies and the L-corrections
  have key : Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 0) (Meet.jLeaf f w 4) ∧
      Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 4)
        (Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oStemL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 3) (Meet.jLeaf f w 5) ∧
      Relation.ReflTransGen (LeavesMeet f w .J)
        (Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oStemL f v false 0)) (Meet.jLeaf f w 5) ∧
      Relation.ReflTransGen (LeavesMeet f w .J)
        (Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oBridgeL f v true))
        (Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oHeadL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .J)
        (Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oHeadL f v false (2 * Meet.oK v + 1)))
        (Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oHeadL f v true 0)) := by
    cases hW : W1Odd pre
    · refine ⟨Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (Meet.aoJ w .dsP1Plus + 0)
          (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
          (Meet.mem_sites_std hQ QX (by qgeo hw hv ep ek hW) (oQ _ _)), ?_, ?_, ?_, ?_, ?_⟩
      · exact Meet.edge (mq 4 (by omega)) (mS true _ _ hm2) (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0)))
          (Meet.mem_sites_std hQ QY (by abel) (oQ _ _))
          (Meet.oStem_site dS SQ1 (by qgeo hw hv ep ek hW))
      · exact Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
          (Meet.aoJ w .dsP1Minus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1 +
            (vP1 w + vP2 w + (1, -1) - 0))
          (Meet.mem_sites_std hP (PH _ P0) (by abel) (oP _ _))
          (Meet.mem_sites_std hQ (QH _ QX) (by qgeo hw hv ep ek hW) (oQ _ _))
      · exact Meet.edge (mS false _ _ hm1) (mq 5 (by omega)) (Meet.aoJ w .q1Minus + ((1, 0) : Site))
          (Meet.oStem_site dS SQY (by qgeo hw hv ep ek hW))
          (Meet.mem_sites_std hQ Q1 (by abel) (oQ _ _))
      · exact Meet.edge mB2 mH0 _ (Meet.oBridge_site dB (SPH _ SP0) rfl)
          (Meet.oHead_site h2' htr HDX hODX
            (by rw [htr, Meet.altD_even h2 hpre]; qgeo hw hv ep ek hW))
      · exact Meet.edge mHl mH0 _ (Meet.oHead_site h2' htr H0 hO0 rfl)
          (Meet.oHead_site h2' htr HX hOX (by qgeo hw hv ep ek hW))
    · refine ⟨Meet.edge (mq 0 (by omega)) (mq 4 (by omega)) (Meet.aoJ w .dsP1Plus + vP1 w)
          (Meet.mem_sites_std hP PX (by abel) (oP _ _))
          (Meet.mem_sites_std hQ Q0 (by qgeo hw hv ep ek hW) (oQ _ _)), ?_, ?_, ?_, ?_, ?_⟩
      · exact Meet.edge (mq 4 (by omega)) (mS true _ _ hm2) (Meet.aoJ w .q1Plus + (vQ2 w + (1, 0)))
          (Meet.mem_sites_std hQ QY (by abel) (oQ _ _))
          (Meet.oStem_site dS SQ1 (by qgeo hw hv ep ek hW))
      · exact Meet.edge (mq 3 (by omega)) (mq 5 (by omega))
          (Meet.aoJ w .dsP1Minus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).1 +
            (vP1 w + vP2 w + (1, -1) - vP1 w))
          (Meet.mem_sites_std hP (PH _ PX) (by abel) (oP _ _))
          (Meet.mem_sites_std hQ (QH _ Q0) (by qgeo hw hv ep ek hW) (oQ _ _))
      · exact Meet.edge (mS false _ _ hm1) (mq 5 (by omega)) (Meet.aoJ w .q1Minus + ((1, 0) : Site))
          (Meet.oStem_site dS SQY (by qgeo hw hv ep ek hW))
          (Meet.mem_sites_std hQ Q1 (by abel) (oQ _ _))
      · exact Meet.edge mB2 mH0 _ (Meet.oBridge_site dB (SPH _ SPX) rfl)
          (Meet.oHead_site h2' htr HD0 hOD0
            (by rw [htr, Meet.altD_even h2 hpre]; qgeo hw hv ep ek hW))
      · exact Meet.edge mHl mH0 _ (Meet.oHead_site h2' htr HX hOX rfl)
          (Meet.oHead_site h2' htr H0 hO0 (by qgeo hw hv ep ek hW))
  obtain ⟨e04, e4p, e35, em5, ebh, ehh⟩ := key
  -- every leaf is joined to the first copy
  have toP : Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 0)
      (Meet.cmp (Meet.jSp w) (Meet.jAp w) (Meet.oHeadL f v true 0)) :=
          e04.trans (e4p.trans (bp.trans ebh))
  have toM : Relation.ReflTransGen (LeavesMeet f w .J) (Meet.jLeaf f w 0)
      (Meet.cmp (Meet.jSm w) (Meet.jAm w) (Meet.oStemL f v false 0)) :=
    toP.trans
        ((Meet.chain_symm ehh).trans ((Meet.chain_symm (hm _ (by simp [Meet.nh]; omega))).trans
      (Meet.chain_symm (lm rfl))))
  refine Meet.meet_of_hub (Meet.jLeaf f w 0) fun l hl => ?_
  rw [hL] at hl
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (((rfl | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩) | (rfl | rfl | rfl))
  · exact .refl
  · rcases Meet.mem_oddLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toM.trans (sm j hj)
    · exact toM.trans bm
    · exact toM.trans ((lm rfl).trans (hm i hi))
  · rcases Meet.mem_oddLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e04.trans (e4p.trans (sp j hj))
    · exact e04.trans (e4p.trans bp)
    · exact toP.trans (hp i hi)
  · exact (toM.trans em5).trans (Meet.chain_symm e35)
  · exact e04
  · exact toM.trans em5

end FLatticePaper.Section9.Ident
