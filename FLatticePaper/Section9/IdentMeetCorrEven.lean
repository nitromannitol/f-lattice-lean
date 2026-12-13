import FLatticePaper.Section9.IdentMeetCorrEvenL

/-! # The leaves of a corrected tile decomposition meet: after a letter `3` (the proof of Proposition 9.2)

After a letter `3` the odd standard tile `P` and the even alternate tile `H` have two copies
replaced by the even L-corrections `o^{L,±}` of the word before the letter. Each L-correction is
joined inside (stems, bridge, heads), the copies meet at standard corners, the first stems and
the bridges of the L-corrections meet copies of the tile, and the last head of the `+`
correction meets the first head of the `-` correction. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.SurgicalDict FLatticePaper.Construction

/-- The leaves of the odd standard tile after a letter `3`, when `W_1` is even. -/
private theorem leaves_P_corrF (f : Word → JSlice) (w : Word) (hc : w.getLast? = some Digit.three)
    (hW : W1Odd w = false) :
    leaves f w .P = [Meet.pLeaf f w 0, Meet.pLeaf f w 1, Meet.pLeaf f w 2] ++
      (evenLLeaves f w.dropLast true false).map
        (Meet.cmp (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus)) ++
      (evenLLeaves f w.dropLast false false).map
        (Meet.cmp (p0Off w .q1DMinus) (p0Aff w .q1DMinus)) ++
      [Meet.pLeaf f w 5] := by
  have h : decide (w.getLast? = some Digit.three) = true := by simpa using hc
  simp [leaves, tileOddPieces, expand, h, hW, stdPiece]
  refine ⟨rfl, rfl, ?_⟩; (try refine ⟨rfl, ?_⟩); rfl

/-- The leaves of the odd standard tile after a letter `3`, when `W_1` is odd. -/
private theorem leaves_P_corrT (f : Word → JSlice) (w : Word) (hc : w.getLast? = some Digit.three)
    (hW : W1Odd w = true) :
    leaves f w .P = [Meet.pLeaf f w 0, Meet.pLeaf f w 1] ++
      (evenLLeaves f w.dropLast true false).map (Meet.cmp (p0Off w .q1DPlus) (p0Aff w .q1DPlus)) ++
      [Meet.pLeaf f w 3, Meet.pLeaf f w 4] ++
      (evenLLeaves f w.dropLast false false).map
        (Meet.cmp (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus)) := by
  have h : decide (w.getLast? = some Digit.three) = true := by simpa using hc
  simp [leaves, tileOddPieces, expand, h, hW, stdPiece]
  refine ⟨rfl, rfl, ?_⟩; (try refine ⟨rfl, ?_⟩); rfl

private theorem regsAt_snoc_three_fst (x : Word) :
    (regsAt (x ++ [Digit.three])).1 = (regsAt x).1 := by
  rw [JointRot.regsAt_append_singleton]; rfl

private theorem regsAt_rep3_fst (x : Word) (m : ℕ) :
    (regsAt (x ++ List.replicate m Digit.three)).1 = (regsAt x).1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, regsAt_snoc_three_fst, ih]

/-- The vector identities of a tile after the letters `d 3^(k+1)`: every vector in the parents
of the prefix, both coordinates by `ring`. -/
local macro "pgeo " hw:ident hv:ident ep:ident ek:ident hW:ident : tactic =>
  `(tactic| ((try simp only [Meet.eCB, Meet.eHC, Meet.eKC]); ext <;> simp only [$hw:ident,
    $hv:ident, $ep:ident, $ek:ident, $hW:ident, Meet.ePre, Meet.eK, p0Off, offsetP0, q0Off,
    offsetQ0, evenLInitOff, altOff, SurgicalAlt.coeffOff, evenKCoeff, Meet.nh, Meet.aoH,
    SurgicalAlt.altQ0Coeff, altShifts, Meet.W1Odd_rep3, ConnectedAltL.W1Odd_snoc_three, vP1, vP2,
    vQ1, vQ2, texV1Odd, texV1Even, texV2, parentsAt_append_singleton, Meet.parentsAt_rep3,
    Parents.step, Parents.current, Parents.combine, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_neg, Prod.snd_neg, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.cast_mul, Nat.cast_ofNat, mul_zero, mul_one, zero_add, add_zero, zero_smul,
    add_tsub_cancel_right] <;> push_cast <;> ring1))

/-- The same with the letter before the trailing `3`s. -/
local macro "pgeoH " hw:ident hv:ident ep:ident ek:ident hW:ident hs:ident : tactic =>
  `(tactic| (simp only [Meet.eCB, Meet.eHC, Meet.eKC, $hs:ident]; pgeo $hw $hv $ep $ek $hW))

/-- The registers and the counts of a word `pre 3^k 3`. -/
private theorem setup3 {pre : Word} {k : ℕ} (hpre : pre.getLast? ≠ some Digit.three) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.three) (hw : w = v ++ [Digit.three]) :
    w.dropLast = v ∧ Meet.ePre v = pre ∧ Meet.eK v = k ∧ (regsAt w).1 = some u1 ∧
      (regsAt w).2 = some v ∧ (regsAt (Meet.ePre v)).1 = some u1 ∧
      (regsAt (Meet.ePre v)).2 = some u2 ∧ w.getLast? = some Digit.three ∧ W1Odd w = W1Odd pre ∧
      W1Odd v = W1Odd pre := by
  have ep : Meet.ePre v = pre := by rw [hv]; exact Meet.stripTrailing_rep pre _ hpre k
  refine ⟨by simp [hw], ep, by rw [hv]; exact Meet.trailingCount_rep pre _ hpre k, ?_,
    by rw [hw, JointRot.regsAt_append_singleton]; rfl, by rw [ep]; exact h1,
    by rw [ep]; exact h2, by simp [hw], ?_, ?_⟩
  · rw [hw, regsAt_snoc_three_fst, hv, regsAt_rep3_fst, h1]
  · rw [hw, ConnectedAltL.W1Odd_snoc_three, hv, Meet.W1Odd_rep3]
  · rw [hv, Meet.W1Odd_rep3]

/-- The leaves of the odd standard tile after the letters `3^(k+1)` meet when `W_1` is even, when
the prefix before the trailing `3`s has both registers, is not a power of `2`, and the odd
alternate tile of its odd register contains the point `B + 1` off its omissions. -/
theorem Meet.meet_P_corrF_gen {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {pre : Word} {k : ℕ}
    (hpre : pre.getLast? ≠ some Digit.three) (hW : W1Odd pre = false) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    (hB : texV2 (fracOdd u1) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u1)
    (hO1 : ((1, 0) : Site) ∉ baseOmit u1 .J) (hOB : texV2 (fracOdd u1) + (1, 0) ∉ baseOmit u1 .J)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.three) (hw : w = v ++ [Digit.three])
    (hd : Meet.eDouble v = false) :
    ∀ l ∈ leaves f w .P, ∀ l' ∈ leaves f w .P, Relation.ReflTransGen (LeavesMeet f w .P) l l' := by
  obtain ⟨hvw, ep', ek', g1, g2, h1', h2', hc, hWw, hWv⟩ := setup3 hpre h1 h2 hv hw
  have ep : stripTrailing Digit.three (pre ++ List.replicate k Digit.three) = pre :=
    Meet.stripTrailing_rep pre _ hpre k
  have ek : trailingCount Digit.three (pre ++ List.replicate k Digit.three) = k :=
    Meet.trailingCount_rep pre _ hpre k
  have hL := leaves_P_corrF f w hc (hWw.trans hW)
  rw [hvw, Meet.evenLLeaves_eq _ _ _ _ hd, Meet.evenLLeaves_eq _ _ _ _ hd] at hL
  have mp : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 → Meet.pLeaf f w i ∈ leaves f w .P := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.evenLList f v true false,
      Meet.cmp (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus) l ∈ leaves f w .P := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.evenLList f v false false,
      Meet.cmp (p0Off w .q1DMinus) (p0Aff w .q1DMinus) l ∈ leaves f w .P := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sp, bp, hp, -, lp⟩ :=
    Meet.evenL_block hf true false _ _ h1' h2' hB hO1 hOB hm1
  obtain ⟨sm, bm, hm, lm, -⟩ :=
    Meet.evenL_block hf false false _ _ h1' h2' hB hO1 hOB hm2
  -- the corners
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.eStem_dom hf h1'
  have dB := Meet.eBridge_dom hf h2'
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨spa, spb⟩ := Meet.regP_periods h1'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners u2 sqa sqb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners u1 spa spb
  have H1 := Meet.eHead_one hf h1'
  have HB : vP2 (Meet.ePre v) + (1, 0) ∈ (Meet.eHead f v).dom := by
    rw [Meet.eHead_dom hf h1', ← spb]; exact hB
  rw [spb] at hOB
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eStemL f v plus 0) ∈ leaves f w .P :=
    fun plus s sa h => h _ (Meet.mem_evenLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eBridgeL f v plus) ∈ leaves f w .P :=
    fun plus s sa h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ (plus : Bool) (s sa : Site) (i : ℕ), i < Meet.nh (Meet.eK v) false →
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eHeadL f v plus i) ∈ leaves f w .P :=
    fun plus s sa i hi h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hl : 2 * Meet.eK v < Meet.nh (Meet.eK v) false := by simp [Meet.nh]; omega
  have h0 : 0 < Meet.nh (Meet.eK v) false := by
    simp only [Meet.nh, Bool.false_eq_true, if_false]; omega
  -- the edges
  have e1 := Meet.edge (mp 0 (by omega)) (mS true _ _ hm1) (p0Off w .p1Plus + 0)
    (Meet.mem_sites_std hP P0 (by abel) (oP _ _)) (Meet.eStem_site dS SPX (by pgeo hw hv ep ek hW))
  have e2 := Meet.edge (mp 0 (by omega)) (mp 5 (by omega))
    (p0Off w .p1Plus + (vP1 w + vP2 w + (1, -1) - ((1, 0) : Site)))
    (Meet.mem_sites_std hP (PH _ P1) (by abel) (oP _ _))
    (Meet.mem_sites_std hQ (QH _ QY) (by pgeo hw hv ep ek hW) (oQ _ _))
  have e3 := Meet.edge (mp 1 (by omega)) (mp 2 (by omega)) (p0Off w .p1Minus + ((1, 0) : Site))
    (Meet.mem_sites_std hP P1 (by abel) (oP _ _))
    (Meet.mem_sites_std hQ QY (by pgeo hw hv ep ek hW) (oQ _ _))
  have e4 := Meet.edge (mp 1 (by omega)) (mS false _ _ hm2) (p0Off w .p1Minus + vP1 w)
    (Meet.mem_sites_std hP PX (by abel) (oP _ _)) (Meet.eStem_site dS SP0 (by pgeo hw hv ep ek hW))
  have e5 := Meet.edge (mp 2 (by omega)) (mB true _ _ hm1) (p0Off w .q1DPlus + vQ1 w)
    (Meet.mem_sites_std hQ QX (by abel) (oQ _ _))
        (Meet.eBridge_site dB SQ0 (by pgeo hw hv ep ek hW))
  have e6 := Meet.edge (mp 5 (by omega)) (mB false _ _ hm2)
    (p0Off w .q1DMinus + vQ1 w + (vQ1 w + vQ2 w + (1, -1) - vQ1 w))
    (Meet.mem_sites_std hQ (QH _ QX) (by abel) (oQ _ _))
    (Meet.eBridge_site dB (SQH _ SQ0) (by pgeo hw hv ep ek hW))
  have e7 : Relation.ReflTransGen (LeavesMeet f w .P)
      (Meet.cmp (p0Off w .q1DMinus) (p0Aff w .q1DMinus) (Meet.eHeadL f v false 0))
      (Meet.cmp (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus) (Meet.eHeadL f v true
          (2 * Meet.eK v))) := by
    cases hs : Meet.eS2 v
    · exact Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
        (Meet.eHead_site h1' H1 hO1 rfl) (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))
    · exact Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
        (Meet.eHead_site h1' H1 hO1 rfl) (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))
  -- every leaf is joined to the first copy
  have toMS := e2.trans (e6.trans (Meet.chain_symm bm))
  have toP1 := toMS.trans (Meet.chain_symm e4)
  have heads : Relation.ReflTransGen (LeavesMeet f w .P) (Meet.pLeaf f w 0)
        (Meet.cmp (p0Off w .q1DPlus + vQ1 w) (p0Aff w .q1DPlus) (Meet.eHeadL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .P) (Meet.pLeaf f w 0)
        (Meet.cmp (p0Off w .q1DMinus) (p0Aff w .q1DMinus) (Meet.eHeadL f v false 0)) := by
    cases hs : Meet.eS2 v
    · have a := toMS.trans (lm rfl (Or.inr hs))
      exact ⟨(a.trans e7).trans (Meet.chain_symm (hp _ hl)), a⟩
    · have a := e1.trans (lp rfl (hWv.trans hW) hs)
      exact ⟨a, (a.trans (hp _ hl)).trans (Meet.chain_symm e7)⟩
  refine Meet.meet_of_hub (Meet.pLeaf f w 0) fun l hl' => ?_
  rw [hL] at hl'
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with ((((rfl | rfl | rfl) | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩) | rfl)
  · exact .refl
  · exact toP1
  · exact toP1.trans e3
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e1.trans (sp j hj)
    · exact e1.trans bp
    · exact heads.1.trans (hp i hi)
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toMS.trans (sm j hj)
    · exact toMS.trans bm
    · exact heads.2.trans (hm i hi)
  · exact e2

/-- The leaves of the odd standard tile after the letters `3^(k+1)` meet when `W_1` is odd, when
the prefix before the trailing `3`s has both registers, is not a power of `2`, and the odd
alternate tile of its odd register contains the point `B + 1` off its omissions. -/
theorem Meet.meet_P_corrT_gen {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {pre : Word} {k : ℕ}
    (hpre : pre.getLast? ≠ some Digit.three) (hW : W1Odd pre = true) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    (hB : texV2 (fracOdd u1) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u1)
    (hO1 : ((1, 0) : Site) ∉ baseOmit u1 .J) (hOB : texV2 (fracOdd u1) + (1, 0) ∉ baseOmit u1 .J)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.three) (hw : w = v ++ [Digit.three])
    (hd : Meet.eDouble v = false) :
    ∀ l ∈ leaves f w .P, ∀ l' ∈ leaves f w .P, Relation.ReflTransGen (LeavesMeet f w .P) l l' := by
  obtain ⟨hvw, ep', ek', g1, g2, h1', h2', hc, hWw, hWv⟩ := setup3 hpre h1 h2 hv hw
  have ep : stripTrailing Digit.three (pre ++ List.replicate k Digit.three) = pre :=
    Meet.stripTrailing_rep pre _ hpre k
  have ek : trailingCount Digit.three (pre ++ List.replicate k Digit.three) = k :=
    Meet.trailingCount_rep pre _ hpre k
  have hL := leaves_P_corrT f w hc (hWw.trans hW)
  rw [hvw, Meet.evenLLeaves_eq _ _ _ _ hd, Meet.evenLLeaves_eq _ _ _ _ hd] at hL
  have mp : ∀ i, i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 → Meet.pLeaf f w i ∈ leaves f w .P := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.evenLList f v true false,
      Meet.cmp (p0Off w .q1DPlus) (p0Aff w .q1DPlus) l ∈ leaves f w .P := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.evenLList f v false false,
      Meet.cmp (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus) l ∈ leaves f w .P := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨l, hl, rfl⟩
  obtain ⟨sp, bp, hp, -, -⟩ :=
    Meet.evenL_block hf true false _ _ h1' h2' hB hO1 hOB hm1
  obtain ⟨sm, bm, hm, lm, -⟩ :=
    Meet.evenL_block hf false false _ _ h1' h2' hB hO1 hOB hm2
  -- the corners
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.eStem_dom hf h1'
  have dB := Meet.eBridge_dom hf h2'
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨spa, spb⟩ := Meet.regP_periods h1'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners u2 sqa sqb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners u1 spa spb
  have H1 := Meet.eHead_one hf h1'
  have HB : vP2 (Meet.ePre v) + (1, 0) ∈ (Meet.eHead f v).dom := by
    rw [Meet.eHead_dom hf h1', ← spb]; exact hB
  rw [spb] at hOB
  have mS : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eStemL f v plus 0) ∈ leaves f w .P :=
    fun plus s sa h => h _ (Meet.mem_evenLList.2 (Or.inl ⟨0, Nat.zero_le _, rfl⟩))
  have mB : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eBridgeL f v plus) ∈ leaves f w .P :=
    fun plus s sa h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ (plus : Bool) (s sa : Site) (i : ℕ), i < Meet.nh (Meet.eK v) false →
      (∀ l ∈ Meet.evenLList f v plus false, Meet.cmp s sa l ∈ leaves f w .P) →
      Meet.cmp s sa (Meet.eHeadL f v plus i) ∈ leaves f w .P :=
    fun plus s sa i hi h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hl : 2 * Meet.eK v < Meet.nh (Meet.eK v) false := by simp [Meet.nh]; omega
  have h0 : 0 < Meet.nh (Meet.eK v) false := by
    simp only [Meet.nh, Bool.false_eq_true, if_false]; omega
  -- the edges
  have e1 := Meet.edge (mp 0 (by omega)) (mS true _ _ hm1) (p0Off w .p1Plus + vP1 w)
    (Meet.mem_sites_std hP PX (by abel) (oP _ _)) (Meet.eStem_site dS SP0 (by pgeo hw hv ep ek hW))
  have e2 := Meet.edge (mp 0 (by omega)) (mp 4 (by omega))
    (p0Off w .p1Plus + (vP2 w + ((1, 0) : Site)))
    (Meet.mem_sites_std hP PY (by abel) (oP _ _))
    (Meet.mem_sites_std hQ Q1 (by pgeo hw hv ep ek hW) (oQ _ _))
  have e3 := Meet.edge (mp 1 (by omega)) (mp 3 (by omega))
    (p0Off w .p1Minus + (vP1 w + vP2 w + (1, -1) - (vP2 w + ((1, 0) : Site))))
    (Meet.mem_sites_std hP (PH _ PY) (by abel) (oP _ _))
    (Meet.mem_sites_std hQ (QH _ Q1) (by pgeo hw hv ep ek hW) (oQ _ _))
  have e4 := Meet.edge (mp 1 (by omega)) (mS false _ _ hm2) (p0Off w .p1Minus + 0)
    (Meet.mem_sites_std hP P0 (by abel) (oP _ _)) (Meet.eStem_site dS SPX (by pgeo hw hv ep ek hW))
  have e5 := Meet.edge (mp 3 (by omega)) (mB true _ _ hm1) (p0Off w .q1DPlus + vQ1 w + 0)
    (Meet.mem_sites_std hQ Q0 (by abel) (oQ _ _))
        (Meet.eBridge_site dB SQX (by pgeo hw hv ep ek hW))
  have e6 := Meet.edge (mp 4 (by omega)) (mB false _ _ hm2)
    (p0Off w .q1DMinus + (vQ1 w + vQ2 w + (1, -1) - 0))
    (Meet.mem_sites_std hQ (QH _ Q0) (by abel) (oQ _ _))
    (Meet.eBridge_site dB (SQH _ SQX) (by pgeo hw hv ep ek hW))
  have e7 : Relation.ReflTransGen (LeavesMeet f w .P)
      (Meet.cmp (p0Off w .q1DMinus + vQ1 w) (p0Aff w .q1DMinus) (Meet.eHeadL f v false 0))
      (Meet.cmp (p0Off w .q1DPlus) (p0Aff w .q1DPlus) (Meet.eHeadL f v true (2 * Meet.eK v))) := by
    cases hs : Meet.eS2 v
    · exact Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
        (Meet.eHead_site h1' H1 hO1 rfl) (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))
    · exact Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
        (Meet.eHead_site h1' H1 hO1 rfl) (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))
  -- every leaf is joined to the first copy
  have toMS := e2.trans (e6.trans (Meet.chain_symm bm))
  have toP1 := toMS.trans (Meet.chain_symm e4)
  have toMH := toMS.trans (lm rfl (Or.inl (hWv.trans hW)))
  have toPH := (toMH.trans e7).trans (Meet.chain_symm (hp _ hl))
  refine Meet.meet_of_hub (Meet.pLeaf f w 0) fun l hl' => ?_
  rw [hL] at hl'
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with ((((rfl | rfl) | ⟨l', hl', rfl⟩) | (rfl | rfl)) | ⟨l', hl', rfl⟩)
  · exact .refl
  · exact toP1
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e1.trans (sp j hj)
    · exact e1.trans bp
    · exact toPH.trans (hp i hi)
  · exact toP1.trans e3
  · exact e2
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toMS.trans (sm j hj)
    · exact toMS.trans bm
    · exact toMH.trans (hm i hi)

/-- The offset of the copy of the even alternate tile replaced by `o^{L,+}`. -/
private abbrev Meet.hSp (w : Word) : Site := Meet.aoH w .dsQ1Plus

/-- Its affine factor. -/
private abbrev hAp (w : Word) : Site := altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)

/-- The offset of the copy replaced by `o^{L,-}`. -/
private abbrev hSm (w : Word) : Site :=
  Meet.aoH w .dsQ1Minus + (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2

/-- Its affine factor. -/
private abbrev hAm (w : Word) : Site :=
  altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w

/-- The leaves of the even alternate tile after a letter `3`. -/
private theorem leaves_H_corr (f : Word → JSlice) (w : Word) (hc : w.getLast? = some Digit.three) :
    leaves f w .H =
      (evenLLeaves f w.dropLast true true).map (Meet.cmp (Meet.hSp w) (hAp w)) ++
      [Meet.hLeaf f w Digit.three 1, Meet.hLeaf f w Digit.three 2] ++
      (evenLLeaves f w.dropLast false true).map (Meet.cmp (hSm w) (hAm w)) ++
      [Meet.hLeaf f w Digit.three 4, Meet.hLeaf f w Digit.three 5] := by
  have h : decide (w.getLast? = some Digit.three) = true := by simpa using hc
  simp [leaves, tileAltEvenPieces, expand, h, hc, SurgicalAlt.altTypeOf, SurgicalAlt.altP1Coeff,
    stdPiece]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The vector identities through the centre `D̂` of the heads. -/
local macro "dgeo " h1:ident hpre:ident hw:ident hv:ident ep:ident ek:ident hW:ident hs:ident
    hs2:ident : tactic =>
  `(tactic| (
    rw [Meet.altD_odd $h1 $hpre, $hW:ident, $hs2:ident]
    simp only [Meet.oddDform]
    pgeoH $hw $hv $ep $ek $hW $hs))

/-- The leaves of the even alternate tile after the letters `3^(k+1)` meet, when the prefix
before the trailing `3`s has both registers, is not a power of `2`, and the odd alternate tile of
its odd register contains the point `B + 1`, and the half-turns of `1` and `B + 1` are off its
omissions. -/
theorem Meet.meet_H_corr_gen {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) {pre : Word} {k : ℕ}
    (hpre : pre.getLast? ≠ some Digit.three) {u1 u2 : Word}
    (h1 : (regsAt pre).1 = some u1) (h2 : (regsAt pre).2 = some u2)
    (hB : texV2 (fracOdd u1) + (1, 0) ∈
      SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles u1)
    (hO1 : ((1, 0) : Site) ∉ baseOmit u1 .J) (hOB : texV2 (fracOdd u1) + (1, 0) ∉ baseOmit u1 .J)
    (hOD1 : altD u1 true - (1, 0) ∉ baseOmit u1 .J)
    (hODB : altD u1 true - (texV2 (fracOdd u1) + (1, 0)) ∉ baseOmit u1 .J)
    {v w : Word} (hv : v = pre ++ List.replicate k Digit.three) (hw : w = v ++ [Digit.three])
    (hd : Meet.eDouble v = false) :
    ∀ l ∈ leaves f w .H, ∀ l' ∈ leaves f w .H, Relation.ReflTransGen (LeavesMeet f w .H) l l' := by
  obtain ⟨hvw, ep', ek', g1, g2, h1', h2', hc, hWw, hWv⟩ := setup3 hpre h1 h2 hv hw
  have ep : stripTrailing Digit.three (pre ++ List.replicate k Digit.three) = pre :=
    Meet.stripTrailing_rep pre _ hpre k
  have ek : trailingCount Digit.three (pre ++ List.replicate k Digit.three) = k :=
    Meet.trailingCount_rep pre _ hpre k
  have hL := leaves_H_corr f w hc
  rw [hvw, Meet.evenLLeaves_eq _ _ _ _ hd, Meet.evenLLeaves_eq _ _ _ _ hd] at hL
  have mp : ∀ i, i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 → Meet.hLeaf f w Digit.three i ∈ leaves f w .H := by
    rintro i (rfl | rfl | rfl | rfl) <;> rw [hL] <;> simp
  have hm1 : ∀ l ∈ Meet.evenLList f v true true, Meet.cmp (Meet.hSp w) (hAp w) l ∈
      leaves f w .H := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨l, hl, rfl⟩))
  have hm2 : ∀ l ∈ Meet.evenLList f v false true, Meet.cmp (hSm w) (hAm w) l ∈ leaves f w .H := by
    intro l hl; rw [hL]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  obtain ⟨sp, bp, hp, -, lp⟩ := Meet.evenL_block hf true true _ _ h1' h2' hB hO1 hOB hm1
  obtain ⟨sm, bm, hm, lm, -⟩ := Meet.evenL_block hf false true _ _ h1' h2' hB hO1 hOB hm2
  -- the corners
  have hP := Meet.dom_regP hf g1
  have hQ := Meet.dom_regQ hf g2
  obtain ⟨pa, pb⟩ := Meet.regP_periods g1
  obtain ⟨qa, qb⟩ := Meet.regQ_periods g2
  obtain ⟨P0, P1, PX, PY, PH⟩ := Meet.odd_corners _ pa pb
  obtain ⟨Q0, Q1, QX, QY, QH⟩ := Meet.even_corners _ qa qb
  have oP := fun p c => Meet.omit_std p (regsAt w).1 .P (Or.inl rfl) c
  have oQ := fun p c => Meet.omit_std p (regsAt w).2 .Q (Or.inr rfl) c
  have dS := Meet.eStem_dom hf h1'
  have dB := Meet.eBridge_dom hf h2'
  obtain ⟨sqa, sqb⟩ := Meet.regQ_periods h2'
  obtain ⟨spa, spb⟩ := Meet.regP_periods h1'
  obtain ⟨SQ0, SQ1, SQX, SQY, SQH⟩ := Meet.even_corners u2 sqa sqb
  obtain ⟨SP0, SP1, SPX, SPY, SPH⟩ := Meet.odd_corners u1 spa spb
  have H1 := Meet.eHead_one hf h1'
  have HB : vP2 (Meet.ePre v) + (1, 0) ∈ (Meet.eHead f v).dom := by
    rw [Meet.eHead_dom hf h1', ← spb]; exact hB
  have HD1 := Meet.eHead_turn hf h1' H1
  have HDB := Meet.eHead_turn hf h1' HB
  rw [spb] at hOB hODB
  have mS : ∀ (plus : Bool) (s sa : Site) (j : ℕ), j ≤ Meet.eK v →
      (∀ l ∈ Meet.evenLList f v plus true, Meet.cmp s sa l ∈ leaves f w .H) →
      Meet.cmp s sa (Meet.eStemL f v plus j) ∈ leaves f w .H :=
    fun plus s sa j hj h => h _ (Meet.mem_evenLList.2 (Or.inl ⟨j, hj, rfl⟩))
  have mB : ∀ (plus : Bool) (s sa : Site),
      (∀ l ∈ Meet.evenLList f v plus true, Meet.cmp s sa l ∈ leaves f w .H) →
      Meet.cmp s sa (Meet.eBridgeL f v plus) ∈ leaves f w .H :=
    fun plus s sa h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inl rfl)))
  have mH : ∀ (plus : Bool) (s sa : Site) (i : ℕ), i < Meet.nh (Meet.eK v) true →
      (∀ l ∈ Meet.evenLList f v plus true, Meet.cmp s sa l ∈ leaves f w .H) →
      Meet.cmp s sa (Meet.eHeadL f v plus i) ∈ leaves f w .H :=
    fun plus s sa i hi h => h _ (Meet.mem_evenLList.2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have hl : 2 * Meet.eK v + 1 < Meet.nh (Meet.eK v) true := by
    simp only [Meet.nh, if_true]; omega
  have h0 : 0 < Meet.nh (Meet.eK v) true := by simp only [Meet.nh, if_true]; omega
  -- the edges between the copies and the first stems
  have key : Relation.ReflTransGen (LeavesMeet f w .H) (Meet.hLeaf f w Digit.three 4) (Meet.cmp
      (Meet.hSp w) (hAp w) (Meet.eStemL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .H) (Meet.hLeaf f w Digit.three 1)
          (Meet.hLeaf f w Digit.three 5) ∧
      Relation.ReflTransGen (LeavesMeet f w .H) (Meet.hLeaf f w Digit.three 2)
          (Meet.hLeaf f w Digit.three 4) ∧
      Relation.ReflTransGen (LeavesMeet f w .H) (Meet.hLeaf f w Digit.three 5) (Meet.cmp (hSm w)
          (hAm w) (Meet.eStemL f v false 0)) := by
    cases hW : W1Odd pre
    · refine
        ⟨Meet.edge (mp 4 (by omega)) (mS true _ _ 0 (Nat.zero_le _) hm1) (Meet.aoH w .p1Plus + 0)
          (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
          (Meet.eStem_site dS SPX (by pgeo hw hv ep ek hW)), ?_, ?_, ?_⟩
      · exact Meet.edge (mp 1 (by omega)) (mp 5 (by omega)) (Meet.hSp w +
            (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 + (vQ2 w + ((1, 0) : Site)))
          (Meet.mem_sites_std hQ QY (by abel) (oQ _ _))
          (Meet.mem_sites_std hP P1 (by pgeo hw hv ep ek hW) (oP _ _))
      · exact Meet.edge (mp 2 (by omega)) (mp 4 (by omega))
          (Meet.aoH w .dsQ1Minus + (vQ1 w + vQ2 w + (1, -1) - (vQ2 w + ((1, 0) : Site))))
          (Meet.mem_sites_std hQ (QH _ QY) (by abel) (oQ _ _))
          (Meet.mem_sites_std hP (PH _ P1) (by pgeo hw hv ep ek hW) (oP _ _))
      · exact Meet.edge (mp 5 (by omega)) (mS false _ _ 0 (Nat.zero_le _) hm2)
          (Meet.aoH w .p1Minus + vP1 w) (Meet.mem_sites_std hP PX (by abel) (oP _ _))
          (Meet.eStem_site dS SP0 (by pgeo hw hv ep ek hW))
    · refine ⟨Meet.edge (mp 4 (by omega)) (mS true _ _ 0 (Nat.zero_le _) hm1)
          (Meet.aoH w .p1Plus + vP1 w) (Meet.mem_sites_std hP PX (by abel) (oP _ _))
          (Meet.eStem_site dS SP0 (by pgeo hw hv ep ek hW)), ?_, ?_, ?_⟩
      · exact Meet.edge (mp 1 (by omega)) (mp 5 (by omega)) (Meet.hSp w +
            (altShifts (W1Odd w) (vP2 w) (vQ1 w)).2 + (vQ1 w + vQ2 w + (1, -1) - ((1, 0) : Site)))
          (Meet.mem_sites_std hQ (QH _ Q1) (by abel) (oQ _ _))
          (Meet.mem_sites_std hP (PH _ PY) (by pgeo hw hv ep ek hW) (oP _ _))
      · exact Meet.edge (mp 2 (by omega)) (mp 4 (by omega))
          (Meet.aoH w .dsQ1Minus + ((1, 0) : Site))
          (Meet.mem_sites_std hQ Q1 (by abel) (oQ _ _))
          (Meet.mem_sites_std hP PY (by pgeo hw hv ep ek hW) (oP _ _))
      · exact Meet.edge (mp 5 (by omega)) (mS false _ _ 0 (Nat.zero_le _) hm2)
          (Meet.aoH w .p1Minus + 0)
          (Meet.mem_sites_std hP P0 (by abel) (oP _ _))
          (Meet.eStem_site dS SPX (by pgeo hw hv ep ek hW))
  obtain ⟨e4p, e15, e24, e5m⟩ := key
  -- the heads
  have links : Relation.ReflTransGen (LeavesMeet f w .H) (Meet.cmp (Meet.hSp w) (hAp w)
      (Meet.eStemL f v true 0)) (Meet.cmp (Meet.hSp w) (hAp w) (Meet.eHeadL f v true 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .H) (Meet.cmp (hSm w) (hAm w)
          (Meet.eStemL f v false 0)) (Meet.cmp (hSm w) (hAm w) (Meet.eHeadL f v false 0)) ∧
      Relation.ReflTransGen (LeavesMeet f w .H) (Meet.cmp (hSm w) (hAm w)
          (Meet.eHeadL f v false 0))
        (Meet.cmp (Meet.hSp w) (hAp w) (Meet.eHeadL f v true (2 * Meet.eK v + 1))) := by
    cases hW : W1Odd pre <;> cases hs : Meet.eS2 v <;>
      have hs2 := (show decide (pre.getLast? = some Digit.two) = Meet.eS2 v by
        simp only [Meet.eS2, ep']).trans hs
    · refine ⟨bp.trans (Meet.edge (mB true _ _ hm1) (mH true _ _ 0 h0 hm1) _
          (Meet.eBridge_site dB (SQH _ SQ1) rfl)
          (Meet.eHead_site h1' HDB hODB (by dgeo h1 hpre hw hv ep ek hW hs hs2))),
        lm rfl (Or.inr hs), Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
          (Meet.eHead_site h1' H1 hO1 rfl)
              (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))⟩
    · refine ⟨lp rfl (hWv.trans hW) hs, bm.trans (Meet.edge (mB false _ _ hm2)
        (mH false _ _ 0 h0 hm2) _
          (Meet.eBridge_site dB (SQH _ SQY) rfl)
          (Meet.eHead_site h1' HD1 hOD1 (by dgeo h1 hpre hw hv ep ek hW hs hs2))),
        Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
          (Meet.eHead_site h1' H1 hO1 rfl)
              (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))⟩
    · refine ⟨bp.trans (Meet.edge (mB true _ _ hm1) (mH true _ _ 0 h0 hm1) _
          (Meet.eBridge_site dB (SQH _ SQ1) rfl)
          (Meet.eHead_site h1' HDB hODB (by dgeo h1 hpre hw hv ep ek hW hs hs2))),
        lm rfl (Or.inl (hWv.trans hW)), Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
          (Meet.eHead_site h1' H1 hO1 rfl)
              (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))⟩
    · refine ⟨(sp _ le_rfl).trans (Meet.edge (mS true _ _ _ le_rfl hm1) (mH true _ _ 0 h0 hm1) _
          (Meet.eStem_site dS (SPH _ SP1) rfl)
          (Meet.eHead_site h1' HDB hODB (by dgeo h1 hpre hw hv ep ek hW hs hs2))),
        lm rfl (Or.inl (hWv.trans hW)), Meet.edge (mH false _ _ 0 h0 hm2) (mH true _ _ _ hl hm1) _
          (Meet.eHead_site h1' H1 hO1 rfl)
              (Meet.eHead_site h1' HB hOB (by pgeoH hw hv ep ek hW hs))⟩
  obtain ⟨lP, lM, e7⟩ := links
  -- every leaf is joined to the copy `4`
  have toPH := e4p.trans lP
  have toMH := (toPH.trans (hp _ hl)).trans (Meet.chain_symm e7)
  have toMS := toMH.trans (Meet.chain_symm lM)
  have to5 := toMS.trans (Meet.chain_symm e5m)
  refine Meet.meet_of_hub (Meet.hLeaf f w Digit.three 4) fun l hl' => ?_
  rw [hL] at hl'
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with (((⟨l', hl', rfl⟩ | (rfl | rfl)) | ⟨l', hl', rfl⟩) | (rfl | rfl))
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact e4p.trans (sp j hj)
    · exact e4p.trans bp
    · exact toPH.trans (hp i hi)
  · exact to5.trans (Meet.chain_symm e15)
  · exact Meet.chain_symm e24
  · rcases Meet.mem_evenLList.1 hl' with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, rfl⟩
    · exact toMS.trans (sm j hj)
    · exact toMS.trans bm
    · exact toMH.trans (hm i hi)
  · exact .refl
  · exact to5

end FLatticePaper.Section9.Ident
