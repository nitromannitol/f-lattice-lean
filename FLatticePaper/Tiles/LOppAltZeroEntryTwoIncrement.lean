import FLatticePaper.Tiles.LOppAltZeroEntryTwoUnshifted

/-! # The entry-two alternate increment

In the direct phase the actual entry-two comparison is an alternate
first-period increment. Its half-turn endpoints remain in the same register. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoIncrement

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings CorrectedCellsBands
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoUnshifted

/-- In the direct phase, the alternate left-string shift plus the odd
first axis is the head displacement in the unshifted normal form. -/
theorem direct_increment_offset (v : Word) (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    altOffsetS v = vP2 v - vQ1 v ∧
      altOffsetS v + vP1 u = vP2 v + vQ1 u := by
  let u := v ++ [Digit.one]
  have hp' : (phase v == 1) = true := hp
  have hshift : altOffsetS v = vP2 v - vQ1 v := by
    apply Prod.ext <;> simp [altOffsetS, hp', vP2, vQ1, texV2, texV1Even] <;> ring
  have haxes : vP1 u = vQ1 u + vQ1 v :=
    LOppAltZeroUnshiftedHead.odd_even_first_period_relation v
  refine ⟨hshift, ?_⟩
  rw [hshift, haxes]
  abel

/-- The alternate half-turn maps both supported direct-increment
endpoints to the reflected pair and determines their value increment. -/
theorem direct_reflected_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) (s : Site)
    (hleft : s + altOffsetS v ∈ (f v).aOdd.dom)
    (hright : s + altOffsetS v + vP1 (v ++ [Digit.one]) ∈ (f v).aOdd.dom) :
    let u := v ++ [Digit.one]
    let A := vP1 u
    let W := vQ1 u
    let U := vQ1 v
    let S := altOffsetS v
    let j := vP2 u + ((1 : ℤ), (-1 : ℤ)) - s
    j - U ∈ (f v).aOdd.dom ∧ j + W ∈ (f v).aOdd.dom ∧
      2 * ((f v).aOdd.val (s + S + A) - (f v).aOdd.val (s + S)) =
        2 * ((f v).aOdd.val (j - U) - (f v).aOdd.val (j + W)) + 2 * dotS (altE v) A := by
  let u := v ++ [Digit.one]
  let A := vP1 u
  let W := vQ1 u
  let U := vQ1 v
  let S := altOffsetS v
  let j := vP2 u + ((1 : ℤ), (-1 : ℤ)) - s
  have haxes : A = W + U := LOppAltZeroUnshiftedHead.odd_even_first_period_relation v
  have hc := LOppAltZeroLeftAnchor.direct_reflected_site v hp s
  have hcenter : altD v true = W + vP2 u + ((1 : ℤ), (-1 : ℤ)) + S := by
    change altD v true - (s + W) = j + S at hc
    calc
      altD v true = (altD v true - (s + W)) + (s + W) := by abel
      _ = (j + S) + (s + W) := by rw [hc]
      _ = W + vP2 u + ((1 : ℤ), (-1 : ℤ)) + S := by dsimp [j]; abel
  have hL : altD v true - (s + S) = j + W := by rw [hcenter]; dsimp [j]; abel
  have hR : altD v true - (s + S + A) = j - U := by
    rw [hcenter, haxes]
    dsimp [j]
    abel
  have ht := (LOppAltZeroLeftAnchor.exit_one_raw_half_turns D hS hA f v hg).2
  have h₀ := ht (s + S) hleft
  have h₁ := ht (s + S + A) hright
  rw [hL] at h₀
  rw [hR] at h₁
  refine ⟨h₁.1, h₀.1, ?_⟩
  simp only [dotS, Prod.fst_add, Prod.snd_add] at h₀ h₁ ⊢
  nlinarith only [h₀.2, h₁.2]

/-- The direct-phase zero anchor satisfies the unshifted alternate band
tests for neighboring proper parent fractions. -/
theorem direct_zero_anchor_band (d n l k : ℤ)
    (hn : 0 < n) (hnd : n < d) (hk : 0 < k) (hkl : k < l) (hl : 3 ≤ l)
    (hdet : n * l - k * d = 1)
    (hpar : EvenSite (((n - d, n + d) : Site) + (2 * d + l, 2 * n + k))) :
    CorrectedCellsBands.Band (2 * d + l, 2 * n + k)
      (n + k - (d + l), n + k + (d + l)) 0 0
      (((n - d, n + d) : Site) + (2 * d + l, 2 * n + k)) := by
  let L := 2 * d + l
  let K := 2 * n + k
  let A : Site := (L, K)
  let B : Site := (n + k - (d + l), n + k + (d + l))
  let Y : Site := (n - d, n + d)
  let V : Site := (k - l, k + l)
  have hL : 0 < L := by dsimp [L]; omega
  have hK : 0 < K := by dsimp [K]; omega
  have hKL : K < L := by dsimp [L, K]; omega
  have hodd : oddSite (Y + A) = false := by
    unfold EvenSite at hpar
    simp only [oddSite, decide_eq_false_iff_not, Y, A, Prod.fst_add, Prod.snd_add]
    dsimp [L, K] at hpar ⊢
    omega
  have hy₀ := mul_nonneg hL.le (show 0 ≤ n + d by omega)
  have hy₁ := mul_nonneg hK.le (show 0 ≤ d - n by omega)
  have hy : 0 ≤ cross A Y := by
    dsimp [A, Y, cross]
    nlinarith only [hy₀, hy₁]
  have hv₀ := mul_nonneg hL.le (show 0 ≤ l + k - 2 by omega)
  have hv₁ := mul_nonneg hK.le (show 0 ≤ l - k by omega)
  have hv : 2 * L ≤ cross A V := by
    dsimp [A, V, cross]
    nlinarith only [hv₀, hv₁]
  have hab : cross A B = cross A Y + cross A V := by
    dsimp [A, B, Y, V, cross]
    ring
  have hxy : cross A (Y + A) = cross A Y := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    ring
  have hxb : cross (Y + A) B = cross A B + 2 := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    dsimp [Y, B]
    nlinarith only [hdet]
  change Band A B 0 0 (Y + A)
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hodd, hxy, hxb]
  by_cases hp : 3 * K ≤ L
  · have ha : allowances A B false =
        (K - L, cross A B - 2 * K, 0, cross A B + 2 * (n + k)) := by
      simp [allowances, probe, A, B, cross, mulI, hp]; (repeat' constructor) <;> ring
    rw [ha]
    exact ⟨by linarith only [hKL, hy],
      by linarith only [hab, hv, hKL],
      by linarith only [hab, hy, hv, hL],
      by linarith only [hn, hk]⟩
  · have ha : allowances A B false =
        (-2 * K, cross A B - L + K, 0, cross A B + 2 * (n + k)) := by
      simp [allowances, probe, A, B, cross, mulI, hp]; (repeat' constructor) <;> ring
    rw [ha]
    exact ⟨by linarith only [hK, hy],
      by linarith only [hab, hv, hL, hK],
      by linarith only [hab, hy, hv, hL],
      by linarith only [hn, hk]⟩

/-- In the direct phase, local odd coordinate zero gives a physical
contact of the added head with the actual transported entry two. -/
theorem direct_zero_anchor (D : JointData)
    (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[2]? = some P ∧ R.off ∈ H.placed ∧ R.off ∈ R.placed := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let R := physicalEntryTwo f v
  let p := (parentsAt v).odd
  let q := (parentsAt v).even
  let Y := vP2 v
  let W := vQ1 u
  let B := vP2 u
  have hvlen : v.length < w.length := by simp [u, w]
  have hproper := SiteScope.proper_of_not_base v hv
  change 0 < p.num ∧ p.num < p.den ∧ 0 < q.num ∧ q.num < q.den at hproper
  have hden := LOppAltZeroMargin.nonbase_denominator_bounds v hv
  have hqden : 3 ≤ q.den := by
    change 2 ≤ p.den ∧ 3 ≤ q.den ∧ _ at hden
    exact hden.2.1
  have hdet : p.num * q.den - q.num * p.den = 1 := by
    have h := AltParentSharedSites.phase_at v
    simp [hp, Fraction.det] at h
    dsimp [p, q]
    nlinarith only [h]
  have hpar : EvenSite (Y + W) :=
    evenSite_add (LOppAltZeroAffine.period_vectors_even v).2.1
      (LOppAltZeroAffine.period_vectors_even u).2.2.1
  have hY : Y = (p.num - p.den, p.num + p.den) := by rfl
  have hW : W = (2 * p.den + q.den, 2 * p.num + q.num) := by
    apply Prod.ext <;>
      simp [W, u, p, q, vQ1, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV1Even]
  have hB' : B = (p.num + q.num - (p.den + q.den),
      p.num + q.num + (p.den + q.den)) := by
    apply Prod.ext <;>
      simp [B, u, p, q, vP2, parentsAt_append_singleton, Parents.step,
        Parents.current, Parents.combine, texV2]
  have hpar' : EvenSite (((p.num - p.den, p.num + p.den) : Site) +
      (2 * p.den + q.den, 2 * p.num + q.num)) := by
    rw [hY, hW] at hpar
    exact hpar
  have hband' := direct_zero_anchor_band p.den p.num q.den q.num
    (by omega) (by omega) (by omega) (by omega) (by omega) hdet hpar'
  have hband : CorrectedCellsBands.Band W B 0 0 (Y + W) := by
    simpa only [hY, hW, hB'] using hband'
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = W := by
    simpa [W, u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb : vP2 v + vQ2 v = B := by
    simpa [B, u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed (Y + W)
  change (Y + W ∈ altOddT v) ↔
    CorrectedCellsBands.Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 (Y + W) ∨
      CorrectedCellsBands.Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (Y + W - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  have hAlt : Y + W ∈ altOddT v := hpoly.2 (Or.inl (by rwa [ha, hb]))
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hr : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have hbv : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hcorners := ConnectedAltL.stdCorners_fst' D f (below f u) u v hr hbv (hg v hvlen).1
  rw [hr] at hcorners
  change JointRot.StdCorners (below f u v).tOdd (vP1 u) (vP2 u) at hcorners
  rw [hbv] at hcorners
  have hOff := head_entry_two_offset D f v
  have hframe := unshifted_frame v
  simp only [hp, if_true] at hframe
  have hcoord : R.off - H.off = Y + W := by rw [hOff, hframe]
  have he2 := (registered_entries D f v).1
  have he4 := (registered_entries D f v).2
  have hreg : (regsAt u).2 = some v := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨heP, _, _⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hv v hreg hg
  refine ⟨he2, he4, heP, ?_, ?_⟩
  · rw [JointRot.mem_placed, LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1, halt, hcoord]
    exact hAlt
  · rw [JointRot.mem_placed]
    change R.off - R.off ∈ (f v).tOdd.dom
    rw [sub_self]
    have hzero : ((0 : ℤ), (0 : ℤ)) = (0 : Site) := by ext <;> rfl
    rw [← hzero]
    exact hcorners.c0

/-- The two phase comparisons are alternate-register increments. The
direct phase also has both reflected endpoints in the actual register. -/
theorem normalized_phase_increments (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH d : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        (W1Odd v = true → R.off ∈ (H 1).placed ∧ R.off ∈ R.placed) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed → W1Odd v = true →
          let s := z - R.off
          let S := altOffsetS v
          let A := vP1 u
          let j := vP2 u + ((1 : ℤ), (-1 : ℤ)) - s
          s + S ∈ (f v).aOdd.dom ∧ s + S + A ∈ (f v).aOdd.dom ∧
          j - vQ1 v ∈ (f v).aOdd.dom ∧ j + vQ1 u ∈ (f v).aOdd.dom ∧
          2 * ((f v).aOdd.val (s + S + A) - (f v).aOdd.val (s + S)) =
            2 * ((f v).aOdd.val (j - vQ1 v) - (f v).aOdd.val (j + vQ1 u)) +
              2 * dotS (altE v) A ∧
          (pieceVal L z - pieceVal P z = C ↔
            (f v).aOdd.val (s + S + A) - (f v).aOdd.val (s + S) =
              K - d + dotS (aP2 v) R.off) ∧
          (pieceVal L z - pieceVal P z = C ↔
            2 * ((f v).aOdd.val (j - vQ1 v) - (f v).aOdd.val (j + vQ1 u)) +
                2 * dotS (altE v) A =
              2 * (K - d + dotS (aP2 v) R.off))) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed → W1Odd v = false →
          let s := z - R.off - vP1 u
          s ∈ (f v).aOdd.dom ∧ s + vP2 v ∈ (f v).aOdd.dom ∧
          (pieceVal L z - pieceVal P z = C ↔
            (f v).aOdd.val (s + vP2 v) - (f v).aOdd.val s - dotS (aP2 v) s =
              K - d + dotS (aP2 v) (vP1 u + R.off))) := by
  let u := v ++ [Digit.one]
  let R := physicalEntryTwo f v
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hscalar⟩ :=
      normalized_left_string_scalar D hS hA hB hAnc hlS f v hv hg
  refine ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, ?_, ?_, ?_⟩
  · intro hp
    have h := direct_zero_anchor D hB f v hv hg hp
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · intro z hzH hzR hp
    let s := z - R.off
    let S := altOffsetS v
    let A := vP1 u
    have h := hscalar z hzH hzR
    simp only [hp, if_true] at h
    have hshift := (direct_increment_offset v hp).2
    have he : s + S + A = s + vP2 v + vQ1 u := by
      calc
        _ = s + (S + A) := by abel
        _ = s + (vP2 v + vQ1 u) := by rw [hshift]
        _ = _ := by abel
    have hright : s + S + A ∈ (f v).aOdd.dom := by
      rw [he]
      exact h.2.2.1
    have hturn := direct_reflected_increment D hS hA f v hg hp s h.2.1 hright
    have hdot : dotS (aP2 v) s - dotS (aP2 v) z = -dotS (aP2 v) R.off := by
      dsimp [s]
      simp only [dotS, Prod.fst_sub, Prod.snd_sub]
      ring
    have hiff := h.2.2.2
    rw [← he] at hiff
    refine ⟨h.2.1, hright, hturn.1, hturn.2.1, hturn.2.2, ?_, ?_⟩
    · constructor
      · intro hz
        have hs := hiff.1 hz
        linarith only [hs, hdot]
      · intro hs
        apply hiff.2
        linarith only [hs, hdot]
    · constructor
      · intro hz
        have hs := hiff.1 hz
        linarith only [hs, hdot, hturn.2.2]
      · intro hs
        apply hiff.2
        linarith only [hs, hdot, hturn.2.2]
  · intro z hzH hzR hp
    let s := z - R.off - vP1 u
    have hp' : (phase v == 1) = false := hp
    have hshift : altOffsetS v = 0 := by simp [altOffsetS, hp']
    have h := hscalar z hzH hzR
    simp only [hp, Bool.false_eq_true, if_false, hshift, add_zero] at h
    have hz : z = s + vP1 u + R.off := by dsimp [s]; abel
    have hdot : dotS (aP2 v) z =
        dotS (aP2 v) s + dotS (aP2 v) (vP1 u + R.off) := by
      rw [hz]
      simp only [dotS, Prod.fst_add, Prod.snd_add]
      ring
    refine ⟨h.2.1, h.2.2.1, ?_⟩
    have hiff := h.2.2.2
    constructor
    · intro hv'
      have hs := hiff.1 hv'
      linarith only [hs, hdot]
    · intro hs
      apply hiff.2
      linarith only [hs, hdot]

/-- In the direct phase, the full entry-two comparison is equivalent to
the actual zero-coordinate anchor and constancy of the alternate increment
relative to that anchor. -/
theorem normalized_direct_anchor_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    let S := altOffsetS v
    let A := vP1 u
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      R.off ∈ (H 1).placed ∧ R.off ∈ R.placed ∧
      ∃ C K bQ bH d : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed,
          (z ∈ (LOppAltZeroStemHeadFrame.physicalStem f v).placed ∨
            z ∈ (H 0).placed ∨ z ∈ (H 1).placed) → pieceVal L z - pieceVal P z = C) ∧
        (∀ y ∈ placedSites (vRevStringAt (vWordOf v false).reverse 0),
          y + altOffsetS v ∈ (f v).aOdd.dom ∧ y ∈ (f v).tOdd.dom ∧
          (f v).aOdd.val (y + altOffsetS v) = (f v).tOdd.val y +
            (if W1Odd v then dotS (aP2 v) y else 0) + d) ∧
        ((∀ z ∈ (H 1).placed, z ∈ R.placed → pieceVal L z - pieceVal P z = C) ↔
          (pieceVal L R.off - pieceVal P R.off = C ∧
            ∀ z ∈ (H 1).placed, z ∈ R.placed →
              (f v).aOdd.val (z - R.off + S + A) - (f v).aOdd.val (z - R.off + S) =
                (f v).aOdd.val (S + A) - (f v).aOdd.val S)) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ (u ++ [Digit.three]) false)
    (CorrectedLQ.affQ (u ++ [Digit.three]) false)
  let R := physicalEntryTwo f v
  let S := altOffsetS v
  let A := vP1 u
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hanchor, hdir, _⟩ :=
      normalized_phase_increments D hS hA hB hAnc hlS f v hv hg
  obtain ⟨hzH, hzR⟩ := hanchor hp
  have hzero := hdir R.off hzH hzR hp
  have hzeroIff : (pieceVal L R.off - pieceVal P R.off = C ↔
      (f v).aOdd.val (S + A) - (f v).aOdd.val S = K - d + dotS (aP2 v) R.off) := by
    have h := hzero.2.2.2.2.2.1
    change (pieceVal L R.off - pieceVal P R.off = C ↔
      (f v).aOdd.val (R.off - R.off + S + A) - (f v).aOdd.val (R.off - R.off + S) =
        K - d + dotS (aP2 v) R.off) at h
    simpa only [sub_self, zero_add] using h
  refine ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, ?_⟩
  constructor
  · intro hall
    have h₀ := hall R.off hzH hzR
    refine ⟨h₀, ?_⟩
    intro z hzH' hzR'
    have hzIff := (hdir z hzH' hzR' hp).2.2.2.2.2.1
    have hz := hzIff.1 (hall z hzH' hzR')
    have h₀' := hzeroIff.1 h₀
    linarith only [hz, h₀']
  · rintro ⟨h₀, hincrement⟩ z hzH' hzR'
    have hzIff := (hdir z hzH' hzR' hp).2.2.2.2.2.1
    have h₀' := hzeroIff.1 h₀
    apply hzIff.2
    have hz := hincrement z hzH' hzR'
    linarith only [hz, h₀']

end FLatticePaper.Tiles.LOppAltZeroEntryTwoIncrement
