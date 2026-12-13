import FLatticePaper.Tiles.LOppAltZeroTwoThirdShort

/-! # Contact normalizations for the third-entry comparison

The head contact and the odd-donor contact give separate period increments.
The odd correction's normalization at the donor contact is kept explicit.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThirdContacts

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights LOppAltZeroTwoThirdTransport

/-- At a shared point of the first two heads, their reading constants differ
by the alternate odd register's transverse-period increment. -/
theorem head_increment (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (b₀ b₁ : ℤ)
    (hb₀ : ∀ z ∈ (head D f (v ++ [Digit.two]) true true 0).placed,
      pieceVal (outer f (v ++ [Digit.two]) true true) z =
        pieceVal (head D f (v ++ [Digit.two]) true true 0) z + b₀)
    (hb₁ : ∀ z ∈ (head D f (v ++ [Digit.two]) true true 1).placed,
      pieceVal (outer f (v ++ [Digit.two]) true true) z =
        pieceVal (head D f (v ++ [Digit.two]) true true 1) z + b₁)
    (hcontact : ∃ z, z ∈ (head D f (v ++ [Digit.two]) true true 0).placed ∧
      z ∈ (head D f (v ++ [Digit.two]) true true 1).placed) :
    let u := v ++ [Digit.two]
    ∃ K : ℤ,
      (∀ x ∈ (f v).aOdd.dom, x + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP2 u) - (f v).aOdd.val x - dotS (aP2 u) x = K) ∧
      b₁ - b₀ = K - dotS (aP2 u) (head D f u true true 1).off := by
  dsimp only
  let u := v ++ [Digit.two]
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  have hv : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  obtain ⟨_, _, _, _, period⟩ := (hg v hv).2
  have hlat : LatticeSelfCompatible (f v).aOdd (vP2 u) (aP2 u) := by
    simpa only [vP2, aP2, ← (JointRot.parents_of_regs u).1 v hr] using period.1.2
  obtain ⟨K, hK⟩ := hlat
  have hs := first_heads_stride D f v
  change H₁.odo = H₀.odo ∧ H₁.off = H₀.off + vP2 u ∧ H₁.aff = H₀.aff + aP2 u at hs
  have ho₀ : H₀.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have ho₁ : H₁.odo = (f v).aOdd := hs.1.trans ho₀
  obtain ⟨z, hz₀, hz₁⟩ := hcontact
  have h := AlternatePeriodComparison.placed_difference hK H₀ H₁ ho₀ ho₁ hs.2.1 hs.2.2 z hz₀ hz₁
  have h₀ := hb₀ z hz₀
  have h₁ := hb₁ z hz₁
  exact ⟨K, hK, by linarith⟩

/-- The standard odd register has the same transverse period as the head. -/
theorem standard_register_period (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    LatticeSelfCompatible (f v).tOdd (vP2 (v ++ [Digit.two])) (aP2 (v ++ [Digit.two])) := by
  let u := v ++ [Digit.two]
  have hv : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hT : TileTranslation (f v).tOdd (texV1Odd ((parentsAt v).current .odd))
      (vP2 u) (aP2 u) := by
    simpa only [vP2, aP2, ← (JointRot.parents_of_regs u).1 v hr] using (hg v hv).2.2.1.1
  obtain ⟨α, β, _, _, h⟩ := hT
  refine ⟨dotS α (vP2 u) - h0 (vP2 u), ?_⟩
  intro x hx hx'
  have h' := h x hx hx'
  simp only [normed, dotS, Prod.fst_add, Prod.snd_add, mul_add] at h' ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- A separate contact of the corrected second and plain third odd donors
expresses their reading constants through the standard period. -/
theorem row_increment (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (k₂ k₃ cRow : ℤ)
    (hk₂ : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      let po := q0Off u .p1DMinus
      let pa := q0Aff u .p1DMinus
      ∀ z, z - C ∈ (stdPiece ((f v).lOdd true false) po pa).placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + k₂)
    (hk₃ : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      let po := q0Off u .p1DMinus
      let pa := q0Aff u .p1DMinus
      ∀ z, z - C ∈ (stdPiece (f v).tOdd (po + vP2 u) (pa + aP2 u)).placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f v).tOdd.val (z - (C + (po + vP2 u))) +
            dotS (a + (pa + aP2 u)) z + k₃)
    (t : Site) (ht : t ∈ (f v).tOdd.dom)
    (htB : t + vP2 (v ++ [Digit.two]) ∈ (f v).tOdd.dom)
    (htL : t + vP2 (v ++ [Digit.two]) ∈ ((f v).lOdd true false).dom)
    (hcRow : ((f v).lOdd true false).val (t + vP2 (v ++ [Digit.two])) =
      (f v).tOdd.val (t + vP2 (v ++ [Digit.two])) + cRow) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let po := q0Off u .p1DMinus
    ∃ K : ℤ,
      (∀ x ∈ (f v).tOdd.dom, x + vP2 u ∈ (f v).tOdd.dom →
        (f v).tOdd.val (x + vP2 u) - (f v).tOdd.val x - dotS (aP2 u) x = K) ∧
      k₃ - k₂ = K + cRow - dotS (aP2 u) (C + po + vP2 u) := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let B := vP2 u
  let z := C + po + (t + B)
  obtain ⟨K, hK⟩ := standard_register_period D f v hg
  refine ⟨K, hK, ?_⟩
  have hp₂ : z - C ∈ (stdPiece ((f v).lOdd true false) po pa).placed := by
    apply (LTransport.mem_placed_std _ _ _ _).2
    have he : z - C - po = t + B := by dsimp [z]; abel
    rw [he]
    exact htL
  have hp₃ : z - C ∈ (stdPiece (f v).tOdd (po + B) (pa + aP2 u)).placed := by
    apply (LTransport.mem_placed_std _ _ _ _).2
    have he : z - C - (po + B) = t := by dsimp [z]; abel
    rw [he]
    exact ht
  have h₂ := hk₂ z hp₂
  have h₃ := hk₃ z hp₃
  have hstd := hK t ht htB
  have he₂ : z - (C + po) = t + B := by dsimp [z]; abel
  have he₃ : z - (C + (po + B)) = t := by dsimp [z]; abel
  rw [he₂] at h₂
  rw [he₃] at h₃
  dsimp [z] at h₂ h₃
  simp only [dotS, Prod.fst_add, Prod.snd_add, add_mul, mul_add] at h₂ h₃ hstd ⊢
  linarith [hcRow]

/-- The residual after the two distinct contact increments. The last term
records the remaining comparison of the two correction normalizations. -/
theorem residual_of_increments (headOff headAff a₂ B C po α : Site) (b₀ b₁ k₂ k₃ c cRow Kalt Kstd : ℤ)
    (hHead : b₁ - b₀ = Kalt - dotS α (headOff + B))
    (hRow : k₃ - k₂ = Kstd + cRow - dotS α (C + po + B)) :
    dotS (headAff - a₂) B + b₁ - b₀ - k₃ + k₂ + c =
      dotS (headAff - a₂) B + Kalt - Kstd + dotS α (C + po - headOff) + (c - cRow) := by
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_add, mul_sub] at hHead hRow ⊢
  linarith

/-- If the correction normalization agrees at the donor contact and on the
retained side, only the two register-period constants remain. -/
theorem residual_of_matched_increments (headOff headAff a₂ B C po α : Site) (b₀ b₁ k₂ k₃ c Kalt Kstd : ℤ)
    (hHead : b₁ - b₀ = Kalt - dotS α (headOff + B))
    (hRow : k₃ - k₂ = Kstd + c - dotS α (C + po + B)) :
    dotS (headAff - a₂) B + b₁ - b₀ - k₃ + k₂ + c =
      dotS (headAff - a₂) B + Kalt - Kstd + dotS α (C + po - headOff) := by
  simpa using residual_of_increments headOff headAff a₂ B C po α b₀ b₁ k₂ k₃ c c Kalt Kstd hHead hRow

end FLatticePaper.Tiles.LOppAltZeroTwoThirdContacts
