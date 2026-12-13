import FLatticePaper.Tiles.LAdjacency
import FLatticePaper.Tiles.LPiecesGeneric
import FLatticePaper.Tiles.PaperAltDomains
import FLatticePaper.Tiles.AltRotBase
import FLatticePaper.Tiles.SiteBase
import FLatticePaper.Tiles.LCorrecRecursion
import FLatticePaper.Tiles.CorrectedDomainsFamily

/-! # The heads of the even L-corrections at the prefixes `2^j 1` (`LAdjacency.LAdjacencyBaseHeadsInput`)

At `w = 2^j 1 3^k` the stems and the bridge of the even L-correction are copies of the base tiles of `2^j`, and the heads are
copies of the base alternate odd tile `T̂ = nearStairAltF D - (0, 1)`, `D = 2 j + 3`, translated along `b = v_{p₂,2} = (-1, D)`
(`p₂ = (j + 1)/(j + 2)`, the odd parent of `2^j 1`). On `T̂` the coordinate `z₂ - z₁` lies in `[-4, 2 D]`, and one step along
`b` moves it by `D + 1`; on the bridge (`nladderN (D - 1)`, or `stairF 3` at `j = 0`) it lies in `[-3, 2 D - 1]`. So two heads
three or more steps apart, and the bridge and a head three or more steps from it, are separated by this strip. At two steps
the strips share one level, and the explicit tiles separate them (the case the bound of the t-coordinate leaves open, as in
`notes/LSEP`). The offsets: head `i` lies at the bridge plus `(-1, -1) + (i + 1) b` for `+` and `-(i + 1) b` for `-`. -/

namespace FLatticePaper.Tiles.LBaseHeads

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointInduction LCorrecProps PaperAltBase

/-- The base word `2^j`. -/
abbrev twos (j : ℕ) : Word := List.replicate j Digit.two

/-- The step `b = (-1, D)`, `D = 2 j + 3`, between consecutive heads. -/
abbrev step (j : ℕ) : Site := ((-1 : ℤ), 2 * (j : ℤ) + 3)

/-! ### The explicit base tiles -/

theorem head_shape (j : ℕ) : altOddT (twos j) = shift (nearStairAltF (2 * (j : ℤ) + 3)) (0, -1) := by
  unfold altOddT
  rw [AltRotStep.altOddTile_of_base _ (AltRotStep.isBase_replicate_two j)]
  change (AltRotStep.B (twos j)).1 = _
  cases j with
  | zero => rfl
  | succ j => rw [AltRotStep.B_two _ (by omega)]

theorem mem_head (j : ℕ) (z : Site) : z ∈ altOddT (twos j) ↔
    AltRotBase.boxP (2 * (j : ℤ) + 3) z.1 (z.2 + 1) ∧ AltRotBase.nearP (2 * (j : ℤ) + 3) z.1 (z.2 + 1) := by
  rw [head_shape, mem_shift, AltRotBase.mem_nearStairAltF_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]

/-- The strip of the head: `-4 ≤ z₂ - z₁ ≤ 2 D`. -/
theorem head_strip (j : ℕ) (z : Site) (h : z ∈ altOddT (twos j)) :
    -4 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * (2 * (j : ℤ) + 3) := by
  rw [mem_head] at h
  obtain ⟨-, h⟩ := h
  omega

theorem mem_bridge_pos (j : ℕ) (hj : 1 ≤ j) (z : Site) : z ∈ evenTile (twos j) ↔
    ((z.1 = -1 ∧ z.2 + 1 = 2 * (2 * (j : ℤ) + 2) + 1) ∨ (z.1 = (2 * (j : ℤ) + 2) + 1 ∧ z.2 + 1 = (2 * (j : ℤ) + 2) - 1) ∨
      (z.2 + 1 - z.1 = 2 * (j : ℤ) + 2 ∧ 0 < z.1 ∧ z.1 < 2 * (j : ℤ) + 2) ∨
      (-1 ≤ z.1 ∧ z.1 ≤ (2 * (j : ℤ) + 2) + 1 ∧ 1 ≤ z.2 + 1 ∧ z.2 + 1 ≤ 3 * (2 * (j : ℤ) + 2) - 1 ∧ -1 ≤ z.2 + 1 - z.1 ∧
        z.2 + 1 - z.1 ≤ 2 * (2 * (j : ℤ) + 2) + 1)) ∧
    ¬((z.1 = -1 ∧ z.2 + 1 ≤ (2 * (j : ℤ) + 2) + 1) ∨ (z.1 = (2 * (j : ℤ) + 2) + 1 ∧ 2 * (2 * (j : ℤ) + 2) - 1 ≤ z.2 + 1)) := by
  rw [SiteBase.evenTile_rep_two j hj, nladderN, mem_shift]
  simp only [nladderF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub, sub_zero,
    sub_neg_eq_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;> omega

theorem mem_bridge_zero (z : Site) : z ∈ evenTile (twos 0) ↔
    (2 - 3 ≤ z.1 ∧ z.1 ≤ 3 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 + 1 ∧ 1 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 3 + 2) ∨
      (z.1 = 0 ∧ z.2 = 0) ∨ (z.1 = 2 ∧ z.2 = 3 + 1) := by
  have e : evenTile (twos 0) = stairF 3 := by
    show evenTile [] = stairF 3
    unfold evenTile childTiles
    simp
  rw [e]
  exact mem_stairF (by norm_num) z

/-- The strip of the bridge: `-3 ≤ z₂ - z₁ ≤ 2 D - 1`. -/
theorem bridge_strip (j : ℕ) (z : Site) (h : z ∈ evenTile (twos j)) :
    -3 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 2 * (2 * (j : ℤ) + 3) - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mem_bridge_zero] at h
    norm_num
    omega
  · rw [mem_bridge_pos j hj] at h
    omega

/-! ### The separations -/

/-- **Two heads at least two steps apart do not meet**: `T̂ ∩ (T̂ - m b) = ∅` for `m ≥ 2`. -/
theorem heads_apart (j : ℕ) (m : ℤ) (hm : 2 ≤ m) (z : Site) (h1 : z ∈ altOddT (twos j))
    (h2 : z + m • step j ∈ altOddT (twos j)) : False := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · rw [mem_head] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    omega
  · have s1 := head_strip j z h1
    have s2 := head_strip j _ h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at s2
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℤ) ≤ 2 * (j : ℤ) + 4)]

/-- **The bridge and a later head of the `-` correction do not meet**: the head `i ≥ 1` is the bridge's offset minus `(i + 1) b`. -/
theorem bridge_minus (j : ℕ) (m : ℤ) (hm : 2 ≤ m) (z : Site) (h1 : z ∈ evenTile (twos j))
    (h2 : z + m • step j ∈ altOddT (twos j)) : False := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · rw [mem_head] at h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [mem_bridge_zero] at h1
      norm_num at h2
      omega
    · rw [mem_bridge_pos j hj] at h1
      omega
  · have s1 := bridge_strip j z h1
    have s2 := head_strip j _ h2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at s2
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℤ) ≤ 2 * (j : ℤ) + 4)]

/-- **The bridge and a later head of the `+` correction do not meet**: the head `i ≥ 1` is the bridge's offset plus
`(-1, -1) + (i + 1) b`. -/
theorem bridge_plus (j : ℕ) (m : ℤ) (hm : 2 ≤ m) (z : Site) (h1 : z ∈ evenTile (twos j))
    (h2 : z - (((-1 : ℤ), (-1 : ℤ)) + m • step j) ∈ altOddT (twos j)) : False := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · rw [mem_head] at h2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [mem_bridge_zero] at h1
      norm_num at h2
      omega
    · rw [mem_bridge_pos j hj] at h1
      omega
  · have s1 := bridge_strip j z h1
    have s2 := head_strip j _ h2
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at s2
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℤ) ≤ 2 * (j : ℤ) + 4)]

/-! ### The pieces at `w = 2^j 1 3^k` -/

open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos eAffAt eStemC eBridgeC eHeadC)


theorem pre_facts (w : Word) (j : ℕ) (hj : stripTrailing Digit.three w = twos j ++ [Digit.one]) :
    ¬ IsBase (stripTrailing Digit.three w) ∧ W1Odd w = true ∧
      decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = false ∧
      SurgicalWeak.regsAt (stripTrailing Digit.three w) = (some (twos j), some (twos j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hj]
    rintro (h | h | h)
    · simp at h
    · exact absurd (h Digit.one (by simp)) (by decide)
    · exact absurd (h Digit.one (by simp)) (by decide)
  · rw [TileHalfTurnL.w1Odd_strip_three, hj]
    unfold W1Odd
    rw [AltRotStep.phase_snoc_one, BaseTileProps.phase_two]
    rfl
  · rw [hj]; simp
  · rw [hj, WeakStepPaper.regsAt_snoc]; rfl

/-- The lattice vectors of the parents `(j + 1)/(j + 2)` and `(2 j + 1)/(2 j + 3)` of `2^j 1`. -/
theorem pre_vecs (w : Word) (j : ℕ) (hj : stripTrailing Digit.three w = twos j ++ [Digit.one]) :
    vP1 (stripTrailing Digit.three w) = (2 * (j : ℤ) + 4, 2 * (j : ℤ) + 2) ∧
      vP2 (stripTrailing Digit.three w) = step j ∧
      vQ1 (stripTrailing Digit.three w) = (2 * (j : ℤ) + 3, 2 * (j : ℤ) + 1) ∧
      vQ2 (stripTrailing Digit.three w) = (-2, 4 * (j : ℤ) + 4) := by
  rw [hj]
  simp only [vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, BaseTileProps.parents_two, Parents.step, Parents.current,
    Parents.combine, texV1Odd, texV1Even, texV2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-- The heads of the even L-correction at `2^j 1 3^k` relative to its bridge. -/
theorem head_off (w : Word) (j : ℕ) (hj : stripTrailing Digit.three w = twos j ++ [Digit.one]) (plus : Bool) (i : ℕ) :
    eHeadPos w plus i = eBridgePos w plus +
      (if plus then ((-1 : ℤ), (-1 : ℤ)) + ((i : ℤ) + 1) • step j else -(((i : ℤ) + 1) • step j)) := by
  obtain ⟨-, ho, hs2, -⟩ := pre_facts w j hj
  obtain ⟨h1, h2, h3, h4⟩ := pre_vecs w j hj
  simp only [eHeadPos, eBridgePos, ho, hs2, altOff, SurgicalAlt.coeffOff, h1, h2, h3, h4]
  cases plus <;> simp only [evenKCoeff, if_false, if_true, Bool.false_eq_true] <;> ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
      smul_eq_mul] <;> ring

private theorem site_eq (a b : Site) (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := Prod.ext h1 h2

/-- **The heads at the prefixes `2^j 1`** (the body of `LAdjacency.LAdjacencyBaseHeadsInput`, without its hypotheses on the
alternate tiles `PaperAltBdry` and `EvenLDefined`, which are not used): the bridge (index `k + 1`) and a head after the first
(index at least `k + 3`), and two heads at least two apart, of the even L-correction at `2^j 1 3^k` do not meet. -/
theorem baseHeads (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (w : Word) (hg : GoodBelow D f w.length) (plus elong : Bool)
    (hj : ∃ j : ℕ, stripTrailing Digit.three w = List.replicate j Digit.two ++ [Digit.one]) (m m' : ℕ) (p q : Piece)
    (hpair : (m = trailingCount Digit.three w + 1 ∧ trailingCount Digit.three w + 3 ≤ m') ∨
      (trailingCount Digit.three w + 2 ≤ m ∧ m + 2 ≤ m'))
    (hp : (LStepAssembly.evenPs D f w plus elong)[m]? = some p)
    (hq : (LStepAssembly.evenPs D f w plus elong)[m']? = some q) : ∀ x, x ∈ p.placed → x ∉ q.placed := by
  intro x hx hx'
  obtain ⟨j, hj⟩ := hj
  obtain ⟨hnb, -, -, hregs⟩ := pre_facts w j hj
  have hreg := LTriangle.not_all _ hnb Digit.two (Or.inr rfl)
  have lu : (twos j).length < w.length := by
    have h1 := JointRot.stripTrailing_length_le Digit.three w
    rw [hj] at h1
    simp only [List.length_append, List.length_replicate, List.length_singleton] at h1 ⊢
    omega
  have hL : LStepAssembly.evenPs D f w plus elong = LAgree.chainTri (f (twos j)).tOdd (f (twos j)).aOdd
      (stdPiece (f (twos j)).tEven (eBridgePos w plus) (eAffAt w plus (eBridgeC w plus))) (trailingCount Digit.three w)
      (2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)) (eStemPos w plus)
      (fun i => eAffAt w plus (eStemC w plus i)) (eHeadPos w plus) (fun i => eAffAt w plus (eHeadC w plus i)) := by
    show evenLPieces _ _ _ _ _ w plus elong = _
    rw [TileHalfTurnL.eLP_eq _ _ _ _ _ w plus elong hreg]
    simp only [hregs, SurgicalWeak.regOdo, JointRot.below_of_lt f w _ lu]
    rfl
  -- the domains of the bridge and of the heads
  have hB : (f (twos j)).tEven.dom = evenTile (twos j) := by
    have h := CorrectedDomainsFamily.reg_dom D hS f w hg (some (twos j)) false
      (fun u hu => by cases hu; exact lu)
    simpa only [SurgicalWeak.regOdo, domOdo, JointRot.below_of_lt f w _ lu] using h
  have hH : (f (twos j)).aOdd.dom = altOddT (twos j) := by
    obtain ⟨-, hWA, hT, -⟩ := (hg (twos j) lu).1
    have hb : IsBase (twos j) := AltRotStep.isBase_replicate_two j
    have hc := hWA.2.2.1 hb
    rw [hA] at hc
    rw [(hT.1 hb).2.2.1]
    exact (PaperAltDomains.altBase_domains _ hb _ _ hc).1
  rw [hL] at hp hq
  rw [JointRot.mem_placed] at hx hx'
  rcases hpair with ⟨rfl, hm'⟩ | ⟨hm, hmm'⟩
  · -- the bridge against the head `i ≥ 1`
    rw [LAgree.get_bridge] at hp
    obtain ⟨i, rfl⟩ : ∃ i, m' = trailingCount Digit.three w + 2 + i := ⟨m' - (trailingCount Digit.three w + 2), by omega⟩
    rw [LAgree.get_head] at hq
    by_cases hi : i < 2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)
    swap
    · rw [if_neg hi] at hq; exact absurd hq (by simp)
    rw [if_pos hi] at hq
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj hq
    simp only [stdPiece] at hx hx'
    rw [hB] at hx
    rw [hH] at hx'
    have hm2 : (2 : ℤ) ≤ (i : ℤ) + 1 := by omega
    cases plus
    · refine bridge_minus j _ hm2 _ hx ?_
      have e : x - eBridgePos w false + ((i : ℤ) + 1) • step j = x - eHeadPos w false i := by
        rw [head_off w j hj false i]
        simp only [Bool.false_eq_true, if_false]
        abel
      rw [e]; exact hx'
    · refine bridge_plus j _ hm2 _ hx ?_
      have e : x - eBridgePos w true - (((-1 : ℤ), (-1 : ℤ)) + ((i : ℤ) + 1) • step j) = x - eHeadPos w true i := by
        rw [head_off w j hj true i]
        simp only [if_true]
        abel
      rw [e]; exact hx'
  · -- two heads `i` and `i' ≥ i + 2`
    obtain ⟨i, rfl⟩ : ∃ i, m = trailingCount Digit.three w + 2 + i := ⟨m - (trailingCount Digit.three w + 2), by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', m' = trailingCount Digit.three w + 2 + i' :=
      ⟨m' - (trailingCount Digit.three w + 2), by omega⟩
    rw [LAgree.get_head] at hp hq
    by_cases hi : i < 2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)
    swap
    · rw [if_neg hi] at hp; exact absurd hp (by simp)
    by_cases hi' : i' < 2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)
    swap
    · rw [if_neg hi'] at hq; exact absurd hq (by simp)
    rw [if_pos hi] at hp
    rw [if_pos hi'] at hq
    obtain rfl := Option.some.inj hp
    obtain rfl := Option.some.inj hq
    simp only [stdPiece] at hx hx'
    rw [hH] at hx hx'
    have hm2 : (2 : ℤ) ≤ (i' : ℤ) - i := by omega
    cases plus
    · refine heads_apart j _ hm2 _ hx ?_
      have e : x - eHeadPos w false i + ((i' : ℤ) - i) • step j = x - eHeadPos w false i' := by
        rw [head_off w j hj false i, head_off w j hj false i']
        simp only [Bool.false_eq_true, if_false]
        apply site_eq <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
      rw [e]; exact hx'
    · refine heads_apart j _ hm2 _ hx' ?_
      have e : x - eHeadPos w true i' + ((i' : ℤ) - i) • step j = x - eHeadPos w true i := by
        rw [head_off w j hj true i, head_off w j hj true i']
        simp only [if_true]
        apply site_eq <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul] <;> ring
      rw [e]; exact hx

end FLatticePaper.Tiles.LBaseHeads
