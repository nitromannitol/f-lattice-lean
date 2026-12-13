import FLatticePaper.Section9.IdentCoverOmitOdd

/-! # The omitted sites of the even L-corrections are supplied (the proof of Proposition 9.2)

The heads of the two even L-corrections of `v = 1 3^k` are copies of the alternate odd tile of
the empty word, which omits ten sites. In the corrected child the heads form one column of step
`(-1, 3)`; each omitted site of a head is a site of the neighbouring head, and at the two ends a
site of the bridge, a copy of `T_{1/3}`.
-/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)

/-! ### The even L-corrections after the prefix `1` -/

/-- The coefficient vector of the head `i` of the even L-correction of `v = 1 3^k`. -/
private def evenHeadC (v : Word) (plus : Bool) (i : ℕ) : SurgicalAlt.AltCoeff :=
  (trailingCount Digit.three v : ℤ) • (evenKCoeff (W1Odd v) plus false).1 +
    (evenKCoeff (W1Odd v) plus false).2.1 + (evenKCoeff (W1Odd v) plus false).2.2.1 +
      ((i : ℤ) + 1) • (evenKCoeff (W1Odd v) plus false).2.2.2

/-- The number of heads of an even L-correction. -/
private def evenNH (v : Word) (elong : Bool) : ℕ :=
  2 * (trailingCount Digit.three v + 1) - (if elong then 0 else 1)

/-- The stem `j` of the even L-correction of `v = 1 3^k`. -/
private def evenStemLeaf (f : Word → JSlice) (v : Word) (plus : Bool) (j : ℕ) : Leaf :=
  Leaf.mk
    (stdPiece (Cover.stdReg f v (regsAt [Digit.one]).1 true)
      (evenLInitOff v plus + altOff [Digit.one] ((j : ℤ) • (evenKCoeff (W1Odd v) plus false).1))
      (evenLInitAff v plus + altAff [Digit.one] ((j : ℤ) • (evenKCoeff (W1Odd v) plus false).1)))
    (regSrc (regsAt [Digit.one]).1 .P)

/-- The bridge of the even L-correction of `v = 1 3^k`. -/
private def evenBridgeLeaf (f : Word → JSlice) (v : Word) (plus : Bool) : Leaf :=
  Leaf.mk
    (stdPiece (Cover.stdReg f v (regsAt [Digit.one]).2 false)
      (evenLInitOff v plus + altOff [Digit.one]
        ((trailingCount Digit.three v : ℤ) • (evenKCoeff (W1Odd v) plus false).1 +
          (evenKCoeff (W1Odd v) plus false).2.1))
      (evenLInitAff v plus + altAff [Digit.one]
        ((trailingCount Digit.three v : ℤ) • (evenKCoeff (W1Odd v) plus false).1 +
          (evenKCoeff (W1Odd v) plus false).2.1)))
    (regSrc (regsAt [Digit.one]).2 .Q)

/-- The head `i` of the even L-correction of `v = 1 3^k`. -/
private def evenHeadLeaf (f : Word → JSlice) (v : Word) (plus : Bool) (i : ℕ) : Leaf :=
  Leaf.mk
    { odo := Cover.altReg f v (regsAt [Digit.one]).1 true,
      off := evenLInitOff v plus + altOff [Digit.one] (evenHeadC v plus i),
      aff := evenLInitAff v plus + altAff [Digit.one] (evenHeadC v plus i),
      exc := ∅ }
    (regSrc (regsAt [Digit.one]).1 .J)

private theorem Cover.evenLLeaves_eq (f : Word → JSlice) (v : Word) (plus elong : Bool)
    (hpre : stripTrailing Digit.three v = [Digit.one]) :
    evenLLeaves f v plus elong =
      (List.range (trailingCount Digit.three v + 1)).map (evenStemLeaf f v plus) ++
        ([evenBridgeLeaf f v plus] ++
          (List.range (evenNH v elong)).map (evenHeadLeaf f v plus)) := by
  unfold evenLLeaves evenLPieces evenLSrcs
  simp only [hpre]
  have hd : (!List.isEmpty [Digit.one] && List.all [Digit.one] fun d => decide (d = Digit.two)) =
      false := rfl
  have h1 : ¬ ((false && (!W1Odd v && !plus)) = true) := by simp
  have h2 : ¬ (false = true) := by simp
  rw [hd, if_neg h1, if_neg h1, if_neg h2, if_neg h2, List.append_nil, List.append_nil,
    List.append_assoc, List.append_assoc,
    List.zipWith_append (by simp), List.zipWith_append (by simp), Cover.zipWith_mk_range,
    Cover.zipWith_mk_range]
  rfl

private theorem evenHead_mem (f : Word → JSlice) (v : Word) (plus elong : Bool)
    (hpre : stripTrailing Digit.three v = [Digit.one]) {i : ℕ} (hi : i < evenNH v elong) :
    evenHeadLeaf f v plus i ∈ evenLLeaves f v plus elong := by
  rw [Cover.evenLLeaves_eq f v plus elong hpre]
  exact List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

private theorem evenBridge_mem (f : Word → JSlice) (v : Word) (plus elong : Bool)
    (hpre : stripTrailing Digit.three v = [Digit.one]) :
    evenBridgeLeaf f v plus ∈ evenLLeaves f v plus elong := by
  rw [Cover.evenLLeaves_eq f v plus elong hpre]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))

/-! ### The column of the heads of the two even L-corrections -/

/-- The position of the head `i` of the even L-correction of sign `plus` of `v = 1 3^k` in the
frame of the corrected child `v 3`. -/
private def evenHeadPos (v : Word) (plus long : Bool) (i : ℕ) : Site :=
  CorrectedHeadColumn.evenOff v plus long +
    (evenLInitOff v plus + altOff [Digit.one] (evenHeadC v plus i))

/-- The position of the bridge of the even L-correction of sign `plus` of `v = 1 3^k`. -/
private def evenBridgePos (v : Word) (plus long : Bool) : Site :=
  CorrectedHeadColumn.evenOff v plus long +
    (evenLInitOff v plus + altOff [Digit.one]
      ((trailingCount Digit.three v : ℤ) • (evenKCoeff (W1Odd v) plus false).1 +
        (evenKCoeff (W1Odd v) plus false).2.1))

private theorem even_stride (v : Word) (plus : Bool) :
    altOff [Digit.one] (evenKCoeff (W1Odd v) plus false).2.2.2 =
      if plus then ((-1 : ℤ), (3 : ℤ)) else ((1 : ℤ), (-3 : ℤ)) := by
  cases plus <;> cases W1Odd v <;> rfl

private theorem evenHeadPos_succ (v : Word) (plus long : Bool) (i : ℕ) :
    evenHeadPos v plus long i = evenHeadPos v plus long 0 +
      (i : ℤ) • (if plus then ((-1 : ℤ), (3 : ℤ)) else ((1 : ℤ), (-3 : ℤ))) := by
  simp only [evenHeadPos, evenHeadC, LCorrecRecursion.altOff_add,
    LCorrecRecursion.altOff_smul, Nat.cast_zero, zero_add, add_smul, one_smul, even_stride]
  abel

private theorem w1Odd_one_threes (v : Word) (hpre : stripTrailing Digit.three v = [Digit.one]) :
    W1Odd v = true := by
  rw [← JointRot.strip_append_replicate Digit.three v, hpre]
  unfold W1Odd phase
  simp [List.count_replicate]

private theorem evenHeadPos_ends (v : Word) (long : Bool)
    (hpre : stripTrailing Digit.three v = [Digit.one]) :
    evenHeadPos v false long 0 =
      evenHeadPos v true long 0 + (evenNH v long : ℤ) • ((-1 : ℤ), (3 : ℤ)) := by
  have ev : [Digit.one] ++ List.replicate (trailingCount Digit.three v) Digit.three = v := by
    rw [← hpre]; exact JointRot.strip_append_replicate _ _
  have ew : [Digit.one] ++ List.replicate (trailingCount Digit.three v + 1) Digit.three =
      v ++ [Digit.three] := by
    rw [List.replicate_succ', ← List.append_assoc, ev]
  obtain ⟨a, b, c, d⟩ := ev ▸ CorrectedHeadColumn.three_periods [Digit.one]
    (trailingCount Digit.three v)
  obtain ⟨a', b', c', d'⟩ := ew ▸ CorrectedHeadColumn.three_periods [Digit.one]
    (trailingCount Digit.three v + 1)
  have hw : W1Odd (v ++ [Digit.three]) = W1Odd v := JointRot.phase_snoc_three v
  have h := w1Odd_one_threes v hpre
  have n : (evenNH v long : ℤ) =
      2 * (trailingCount Digit.three v : ℤ) + (if long then 2 else 1) := by
    cases long <;> simp [evenNH] <;> omega
  rw [n]
  have e1 : vP1 [Digit.one] = (4, 2) := rfl
  have e2 : vP2 [Digit.one] = (-1, 3) := rfl
  have e3 : vQ1 [Digit.one] = (3, 1) := rfl
  have e4 : vQ2 [Digit.one] = (-2, 4) := rfl
  cases long
  all_goals apply Prod.ext
  all_goals simp [evenHeadPos, evenHeadC, CorrectedHeadColumn.evenOff, evenLInitOff,
    evenKCoeff, hw, h, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, q0Off, p0Off,
    SurgicalDict.offsetQ0, SurgicalDict.offsetP0, altOff, SurgicalAlt.coeffOff, b, c, d, a',
    b', c', d', e1, e2, e3, e4]
  all_goals ring

/-- The first head lies at `(-2, 2)` (sign `+`) or `(1, -3)` (sign `-`) from the bridge. -/
private theorem evenEnds (v : Word) (hpre : stripTrailing Digit.three v = [Digit.one])
    (plus long : Bool) :
    evenHeadPos v plus long 0 = evenBridgePos v plus long +
      (if plus then ((-2 : ℤ), (2 : ℤ)) else ((1 : ℤ), (-3 : ℤ))) := by
  have h := w1Odd_one_threes v hpre
  simp only [evenHeadPos, evenBridgePos, evenHeadC, h,
    LCorrecRecursion.altOff_add, LCorrecRecursion.altOff_smul]
  cases plus
  · have e : altOff [Digit.one] (evenKCoeff true false false).2.2.1 +
        ((0 : ℕ) + 1 : ℤ) • altOff [Digit.one] (evenKCoeff true false false).2.2.2 =
        ((1 : ℤ), (-3 : ℤ)) := rfl
    simp only [Bool.false_eq_true, if_false]
    rw [← e]
    abel
  · have e : altOff [Digit.one] (evenKCoeff true true false).2.2.1 +
        ((0 : ℕ) + 1 : ℤ) • altOff [Digit.one] (evenKCoeff true true false).2.2.2 =
        ((-2 : ℤ), (2 : ℤ)) := rfl
    simp only [if_true]
    rw [← e]
    abel

/-! ### The base tiles of the empty word -/

theorem Cover.regsAt_one : regsAt [Digit.one] = (some [], some []) := rfl

private theorem Cover.physCentre_J_nil : physCentre [] .J = (3, 5) := by
  have hp := Cover.parents_threes 0
  simp only [List.replicate_zero] at hp
  simp [physCentre, physD, physV, wordSign, hp, Construction.texV1Odd, Construction.texV1Even,
    Construction.texV2]

theorem Cover.mem_baseOmit_J_nil {z : Site} (h : z ∈ baseOmit [] .J) :
    z = (3, 0) ∨ z = (3, 1) ∨ z = (4, 0) ∨ z = (4, 1) ∨ z = (4, 2) ∨
      z = (0, 5) ∨ z = (0, 4) ∨ z = (-1, 5) ∨ z = (-1, 4) ∨ z = (-1, 3) := by
  simp only [baseOmit, baseOmitListed, Set.mem_union, Set.mem_setOf_eq, Cover.physCentre_J_nil,
    true_and] at h
  rcases h with h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have e : z = (3, 5) - ((3, 5) - z) := by abel
    rcases h with h | h | h | h | h <;> rw [e, h] <;> norm_num

private theorem aOdd_dom_nil {f : Word → JSlice}
    (hf : IsJointFamily JointFamilyPaper.paperJointData f) :
    (f []).aOdd.dom = Standard.shift (PaperAltBase.nearStairAltF 3) (0, -1) := by
  rw [Meet.dom_aOdd hf, AltRotStep.altOddTile_of_base _ (by simpa using Cover.isBase_threes 0)]
  simp [PaperAltBase.paperAltBaseTiles]

/-- A site of the alternate odd tile of the empty word, off its omissions. -/
private def GoodJ (y : Site) : Prop :=
  y ∈ Standard.shift (PaperAltBase.nearStairAltF 3) (0, -1) ∧ y ∉ baseOmit [] .J

/-- The five omitted sites moved by `(-1, 3)` and the five half-turned ones moved by `(1, -3)`
are good sites of the alternate odd tile of the empty word. -/
private theorem goodJ (y : Site)
    (hy : y = (2, 3) ∨ y = (2, 4) ∨ y = (3, 3) ∨ y = (3, 4) ∨ y = (3, 5) ∨
      y = (1, 2) ∨ y = (1, 1) ∨ y = (0, 2) ∨ y = (0, 1) ∨ y = (0, 0)) : GoodJ y := by
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at hy
  refine ⟨?_, ?_⟩
  · rw [Standard.mem_shift]
    simp only [PaperAltBase.nearStairAltF, PaperAltBase.boxF, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro h
    have h' := Cover.mem_baseOmit_J_nil h
    simp only [Prod.mk.injEq] at h'
    omega

theorem Cover.stairF_three (y : Site)
    (hy : y = (1, 2) ∨ y = (1, 3) ∨ y = (2, 2) ∨ y = (2, 3) ∨ y = (2, 4) ∨
      y = (1, 1) ∨ y = (0, 2) ∨ y = (0, 1) ∨ y = (0, 0)) : y ∈ Standard.stairF 3 := by
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk.injEq] at hy
  simp only [Standard.stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-! ### The supplying leaves of the even L-corrections -/

private theorem nil_lt {v : Word} (hpre : stripTrailing Digit.three v = [Digit.one]) :
    ([] : Word).length < v.length := by
  have h := congrArg List.length (JointRot.strip_append_replicate Digit.three v)
  rw [hpre] at h
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  simp only [List.length_nil]
  omega

section EvenSupply

variable {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
  {v : Word} (hpre : stripTrailing Digit.three v = [Digit.one])
  {long : Bool} {A : Bool → Site} {InT : Leaf → Prop}
  (hIn : ∀ σ : Bool, ∀ l ∈ evenLLeaves f v σ long,
    InT (Cover.cmpLeaf (CorrectedHeadColumn.evenOff v σ long) (A σ) l))
include hf hpre hIn

/-- A good site of the alternate odd tile of `[]` placed by an even head is a site of it. -/
private theorem evenHeadSupply (σ : Bool) (i : ℕ) (hi : i < evenNH v long) (x : Site)
    (hy : GoodJ (x - evenHeadPos v σ long i)) : ∃ l', InT l' ∧ x ∈ l'.sites := by
  refine ⟨_, hIn σ _ (evenHead_mem f v σ long hpre hi), ?_⟩
  rw [Cover.sites_cmpLeaf, Cover.mem_sites_iff]
  have e : x - CorrectedHeadColumn.evenOff v σ long - (evenHeadLeaf f v σ i).piece.off =
      x - evenHeadPos v σ long i := by
    simp only [evenHeadLeaf, evenHeadPos, sub_sub]
  rw [e]
  obtain ⟨h1, h2⟩ := hy
  refine ⟨?_, by simp [evenHeadLeaf], ?_⟩
  · simp only [evenHeadLeaf, Cover.altReg, Cover.regsAt_one, regOdo]
    rw [JointRot.below_of_lt f v _ (nil_lt hpre), aOdd_dom_nil hf]
    exact h1
  · simpa [evenHeadLeaf, Leaf.omit, regSrc, Cover.regsAt_one] using h2

/-- A site of `T_{1/3}` placed by the bridge of an even L-correction is a site of it. -/
private theorem evenBridgeSupply (σ : Bool) (x : Site)
    (hy : x - evenBridgePos v σ long ∈ Standard.stairF 3) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  refine ⟨_, hIn σ _ (evenBridge_mem f v σ long hpre), ?_⟩
  rw [Cover.sites_cmpLeaf, Cover.mem_sites_iff]
  have e : x - CorrectedHeadColumn.evenOff v σ long - (evenBridgeLeaf f v σ).piece.off =
      x - evenBridgePos v σ long := by
    simp only [evenBridgeLeaf, evenBridgePos, stdPiece, sub_sub]
  rw [e]
  refine ⟨?_, by simp [evenBridgeLeaf, stdPiece], ?_⟩
  · simp only [evenBridgeLeaf, stdPiece, Cover.stdReg, Cover.regsAt_one, regOdo]
    rw [JointRot.below_of_lt f v _ (nil_lt hpre)]
    have h3 := Cover.tEven_dom_threes hf 0
    simp only [List.replicate_zero, CharP.cast_eq_zero, mul_zero, zero_add] at h3
    rw [h3]
    exact hy
  · simp [evenBridgeLeaf, Leaf.omit, regSrc, Cover.regsAt_one, baseOmit, baseOmitListed]

/-- **The even column.** Every omitted site of a leaf of the two even L-corrections of
`v = 1 3^k`, placed in the corrected child, is a site of a leaf of one of them: of the
neighbouring head in the column, or of the bridge at the two ends (the proof of Proposition 9.2). -/
theorem Cover.evenColumn (σ : Bool) (l : Leaf) (hl : l ∈ evenLLeaves f v σ long) (x : Site)
    (hx : x - CorrectedHeadColumn.evenOff v σ long - l.piece.off ∈ l.omit) :
    ∃ l', InT l' ∧ x ∈ l'.sites := by
  rw [Cover.evenLLeaves_eq f v σ long hpre] at hl
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hl
  rcases hl with ⟨j, -, rfl⟩ | rfl | ⟨i, hi, rfl⟩
  · exfalso
    simp [evenStemLeaf, Leaf.omit, regSrc, Cover.regsAt_one, baseOmit, baseOmitListed] at hx
  · exfalso
    simp [evenBridgeLeaf, Leaf.omit, regSrc, Cover.regsAt_one, baseOmit, baseOmitListed] at hx
  have hz : x - evenHeadPos v σ long i ∈ baseOmit [] .J := by
    simpa [evenHeadLeaf, evenHeadPos, sub_sub, Leaf.omit, regSrc, Cover.regsAt_one] using hx
  have hz' := Cover.mem_baseOmit_J_nil hz
  have hm1 : 1 ≤ evenNH v long := by rw [evenNH]; split_ifs <;> omega
  have hpos : ∀ (τ : Bool) (j : ℕ), evenHeadPos v τ long j =
      evenHeadPos v true long 0 +
        (if τ then (j : ℤ) else (evenNH v long : ℤ) - j) • ((-1 : ℤ), (3 : ℤ)) := by
    intro τ j
    cases τ
    · rw [evenHeadPos_succ, evenHeadPos_ends v long hpre]
      simp only [Bool.false_eq_true, if_false, sub_smul]
      ext <;> simp <;> ring
    · rw [evenHeadPos_succ]
      simp
  have key : ∀ c : ℤ, 0 ≤ c → c ≤ evenNH v long → ∀ y, GoodJ y →
      x = evenHeadPos v true long 0 + c • ((-1 : ℤ), (3 : ℤ)) + y →
      ∃ l', InT l' ∧ x ∈ l'.sites := by
    intro c hc0 hcm y hy hxy
    by_cases hlt : c < evenNH v long
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
      refine evenHeadSupply hf hpre hIn true n (by omega) x ?_
      rw [hpos true n, hxy]
      simpa using hy
    · refine evenHeadSupply hf hpre hIn false 0 (by omega) x ?_
      rw [hpos false 0, hxy, show c = evenNH v long by omega]
      simpa using hy
  obtain ⟨c0, hc0, hcm, h0, hm', hxc⟩ : ∃ c0 : ℤ, 0 ≤ c0 ∧ c0 ≤ evenNH v long ∧
      (c0 = 0 → σ = true ∧ i = 0) ∧ (c0 = evenNH v long → σ = false ∧ i = 0) ∧
        evenHeadPos v σ long i = evenHeadPos v true long 0 + c0 • ((-1 : ℤ), (3 : ℤ)) := by
    refine ⟨if σ then (i : ℤ) else (evenNH v long : ℤ) - i, ?_, ?_, ?_, ?_, hpos σ i⟩ <;>
      cases σ <;> simp <;> omega
  set z := x - evenHeadPos v σ long i with hzdef
  have hx' : x = evenHeadPos v true long 0 + c0 • ((-1 : ℤ), (3 : ℤ)) + z := by
    rw [hzdef, hxc]; abel
  have hLR : (z = (3, 0) ∨ z = (3, 1) ∨ z = (4, 0) ∨ z = (4, 1) ∨ z = (4, 2)) ∨
      (z = (0, 5) ∨ z = (0, 4) ∨ z = (-1, 5) ∨ z = (-1, 4) ∨ z = (-1, 3)) := by
    rcases hz' with h | h | h | h | h | h | h | h | h | h <;> simp [h]
  rcases hLR with hL | hR
  · by_cases hc : 1 ≤ c0
    · refine key (c0 - 1) (by omega) (by omega) (z + ((-1 : ℤ), (3 : ℤ)))
        (goodJ _ (by rcases hL with h | h | h | h | h <;> rw [h] <;> norm_num)) ?_
      rw [hx', sub_smul, one_smul]
      abel
    · obtain ⟨rfl, rfl⟩ := h0 (by omega)
      refine evenBridgeSupply hf hpre hIn true x ?_
      have he := evenEnds v hpre true long
      simp only [if_true] at he
      have : x - evenBridgePos v true long = z + ((-2 : ℤ), (2 : ℤ)) := by
        rw [hzdef, he]; abel
      rw [this]
      exact Cover.stairF_three _ (by rcases hL with h | h | h | h | h <;> rw [h] <;> norm_num)
  · by_cases hc : c0 + 1 ≤ evenNH v long
    · refine key (c0 + 1) (by omega) hc (z + ((1 : ℤ), (-3 : ℤ)))
        (goodJ _ (by rcases hR with h | h | h | h | h <;> rw [h] <;> norm_num)) ?_
      rw [hx', add_smul, one_smul]
      ext <;> simp <;> ring
    · obtain ⟨rfl, rfl⟩ := hm' (by omega)
      refine evenBridgeSupply hf hpre hIn false x ?_
      have he := evenEnds v hpre false long
      simp only [Bool.false_eq_true, if_false] at he
      have : x - evenBridgePos v false long = z + ((1 : ℤ), (-3 : ℤ)) := by
        rw [hzdef, he]; abel
      rw [this]
      exact Cover.stairF_three _ (by rcases hR with h | h | h | h | h <;> rw [h] <;> norm_num)

end EvenSupply

end FLatticePaper.Section9.Ident
