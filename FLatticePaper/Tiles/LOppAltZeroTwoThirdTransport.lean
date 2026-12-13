import FLatticePaper.Tiles.LOppAltZeroTwoThirdEntry

/-! # Value transport between the first two heads

The added-head comparison on the third odd copy follows from the first-head
comparison by translating both the head and the odd donor by one period.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoThirdTransport

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoThirdEntry

/-- The first two elongated heads have the same odometer and differ by one
odd-parent period, including its affine factor. -/
theorem first_heads_stride (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    H₁.odo = H₀.odo ∧ H₁.off = H₀.off + vP2 u ∧ H₁.aff = H₀.aff + aP2 u := by
  dsimp only
  let u := v ++ [Digit.two]
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hs := CorrectedHeadHeights.stride D f u true true 1
  refine ⟨rfl, ?_⟩
  simpa only [Nat.cast_one, one_zsmul, if_true, hpre] using hs

/-- The first elongated head has one reading of the surrounding correction. -/
theorem first_head_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 0).placed,
      pieceVal (outer f u true true) z = pieceVal (head D f u true true 0) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  have hdef : EvenLDefined u := ⟨v, Digit.two, 0, by decide, by simp [u]⟩
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hnb : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hpre]
    exact CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hi : 0 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by
    simp [u, JointRot.trailingCount_snoc]
  exact CorrectedBaseHeads.on_head D f u true true 0 hdef hnb (hg u hlen).1 hi

set_option maxHeartbeats 400000 in
/-- The opposite even child reads its corrected second entry with the actual
physical affine factor and one constant. -/
theorem second_entry_reading (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v) (n : ℕ) (hg : GoodBelow D f n)
    (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let po := q0Off u .p1DMinus
    let pa := q0Aff u .p1DMinus
    let P := stdPiece ((f v).lOdd true false) po pa
    ∃ c : ℤ, ∀ z, z - C ∈ P.placed →
      (f u).tEven.val (z - C) + dotS a z =
        ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let P := stdPiece ((f v).lOdd true false) po pa
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  have he := (CorrectedLQOppTwoNonbase.corrected_entries D f v).1
  have hp : P ∈ TileStepAssembly.tEP D f u := by
    apply List.mem_of_getElem?
    simpa [P, po, pa, CorrectedLQOppStd2.pSubOff, CorrectedLQOppStd2.pSubAff] using he
  obtain ⟨c, hc⟩ := hR.2 P hp
  refine ⟨c - dotS pa C, ?_⟩
  intro z hz
  have h := hc (z - C) hz (by simp [P, stdPiece])
  change (f u).tEven.val (z - C) =
    ((f v).lOdd true false).val (z - C - po) + dotS pa (z - C) + c at h
  change (f u).tEven.val (z - C) + dotS a z =
    ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + (c - dotS pa C)
  rw [show z - (C + po) = z - C - po by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_sub, add_mul] at h ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- The short comparison on the first head transfers to the third-entry
overlap of the added head. The displayed constant keeps the individual
head, donor, and correction normalizations. -/
theorem third_entry_comparison_with_correction (D : JointData)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort)
    (c : ℤ) (hc : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
        (q0Aff u .p1DMinus + aP2 u)
      ∀ z ∈ (head D f u true true 1).placed, z - C ∈ P.placed →
        let t := z - (C + (q0Off u .p1DMinus + vP2 u))
        t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val t = (f v).tOdd.val t + c) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let B := vP2 u
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + B)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ b₀ b₁ k₂ k₃ : ℤ,
      (∀ z ∈ H₀.placed, pieceVal (outer f u true true) z = pieceVal H₀ z + b₀) ∧
      (∀ z ∈ H₁.placed, pieceVal (outer f u true true) z = pieceVal H₁ z + b₁) ∧
      (∀ z, z - C ∈ P₂.placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + q0Off u .p1DMinus)) +
            dotS (a + q0Aff u .p1DMinus) z + k₂) ∧
      (∀ z, z - C ∈ P₃.placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f v).tOdd.val (z - (C + (q0Off u .p1DMinus + B))) +
            dotS (a + (q0Aff u .p1DMinus + aP2 u)) z + k₃) ∧
      (∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        let t := z - (C + (q0Off u .p1DMinus + B))
        ((f v).lOdd true false).val t = (f v).tOdd.val t + c) ∧
      ∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) =
          cShort + dotS (H₀.aff - (a + q0Aff u .p1DMinus)) B + b₁ - b₀ - k₃ + k₂ + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let B := vP2 u
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let P₂ := stdPiece ((f v).lOdd true false) po pa
  let P₃ := stdPiece (f v).tOdd (po + B) (pa + aP2 u)
  obtain ⟨b₀, hb₀⟩ := first_head_reading D f v hv n hg hlen
  obtain ⟨b₁, hb₁⟩ := added_head_reading D f v hv n hg hlen
  obtain ⟨k₂, hk₂⟩ := second_entry_reading D f v hv n hg hlen
  obtain ⟨k₃, hk₃⟩ := third_entry_reading D f v hv n hg hlen
  have hstride := first_heads_stride D f v
  change H₁.odo = H₀.odo ∧ H₁.off = H₀.off + B ∧ H₁.aff = H₀.aff + aP2 u at hstride
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hlen).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  have hp₂ : P₂ ∈ TileStepAssembly.tEP D f u := by
    apply List.mem_of_getElem?
    simpa [P₂, po, pa, CorrectedLQOppStd2.pSubOff, CorrectedLQOppStd2.pSubAff] using
      (CorrectedLQOppTwoNonbase.corrected_entries D f v).1
  refine ⟨b₀, b₁, k₂, k₃, hb₀, hb₁, hk₂, hk₃, ?_, ?_⟩
  · intro z hz hp
    exact (hc z hz hp).2.2
  · intro z hz hp
    let z' := z - B
    let t := z - (C + (po + B))
    have hz' : z' ∈ H₀.placed := by
      apply JointRot.mem_placed.mpr
      have hh := JointRot.mem_placed.mp hz
      rw [hstride.1, hstride.2.1] at hh
      have he : z' - H₀.off = z - (H₀.off + B) := by dsimp [z']; abel
      rwa [he]
    have hcorr := hc z hz hp
    change t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val t = (f v).tOdd.val t + c at hcorr
    have hp₂z : z' - C ∈ P₂.placed := by
      apply (LTransport.mem_placed_std _ _ _ _).2
      have he : z' - C - po = t := by dsimp [z', t]; abel
      rw [he]
      exact hcorr.1
    have hchild : z' - C ∈ (f u).tEven.dom := by
      rw [hR.1]
      exact JointGlue.mem_pieceUnion.mpr ⟨P₂, hp₂, hp₂z⟩
    have hshort' := hshort z' hz' hchild
    have h₀ := hb₀ z' hz'
    have h₁ := hb₁ z hz
    have h₂ := hk₂ z' hp₂z
    have h₃ := hk₃ z hp
    have hcoord : z' - (C + po) = t := by dsimp [z', t]; abel
    rw [hcoord] at h₂
    change (f u).tEven.val (z - C) + dotS a z =
      (f v).tOdd.val t + dotS (a + (pa + aP2 u)) z + k₃ at h₃
    change pieceVal (outer f u true true) z -
      ((f u).tEven.val (z - C) + dotS a z) =
        cShort + dotS (H₀.aff - (a + pa)) B + b₁ - b₀ - k₃ + k₂ + c
    have hvH : pieceVal H₁ z = pieceVal H₀ z' + dotS H₀.aff B + dotS (aP2 u) z := by
      simp only [pieceVal, hstride.1, hstride.2.1, hstride.2.2]
      have he : z - (H₀.off + B) = z' - H₀.off := by dsimp [z']; abel
      rw [he]
      dsimp [z']
      simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_mul, mul_sub]
      ring
    dsimp [z'] at h₂ hshort' h₀ hvH
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_mul, mul_sub] at h₂ h₃ hshort' hvH ⊢
    linarith [h₀, h₁, hshort', hcorr.2.2]

set_option maxHeartbeats 400000 in
/-- The short comparison on the first head transfers to the third-entry
overlap of the added head. The displayed constant keeps the individual
head, donor, and correction normalizations. -/
theorem third_entry_comparison_of_first_head (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let B := vP2 u
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + B)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ b₀ b₁ k₂ k₃ c : ℤ,
      (∀ z ∈ H₀.placed, pieceVal (outer f u true true) z = pieceVal H₀ z + b₀) ∧
      (∀ z ∈ H₁.placed, pieceVal (outer f u true true) z = pieceVal H₁ z + b₁) ∧
      (∀ z, z - C ∈ P₂.placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + q0Off u .p1DMinus)) +
            dotS (a + q0Aff u .p1DMinus) z + k₂) ∧
      (∀ z, z - C ∈ P₃.placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f v).tOdd.val (z - (C + (q0Off u .p1DMinus + B))) +
            dotS (a + (q0Aff u .p1DMinus + aP2 u)) z + k₃) ∧
      (∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        let t := z - (C + (q0Off u .p1DMinus + B))
        ((f v).lOdd true false).val t = (f v).tOdd.val t + c) ∧
      ∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) =
          cShort + dotS (H₀.aff - (a + q0Aff u .p1DMinus)) B + b₁ - b₀ - k₃ + k₂ + c := by
  obtain ⟨c, hc⟩ := third_entry_corrected_values D hS hB hlS f v hv n hg hlen
  obtain ⟨b₀, b₁, k₂, k₃, h₀, h₁, h₂, h₃, hcorr, h⟩ :=
    third_entry_comparison_with_correction D f v hv n hg hlen cShort hshort c hc
  exact ⟨b₀, b₁, k₂, k₃, c, h₀, h₁, h₂, h₃, hcorr, h⟩

/-- A first-head comparison supplies one value difference on the full
third-entry overlap of the added head. -/
theorem third_entry_comparison (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∃ c : ℤ, ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = c) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let P := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ, ∀ z ∈ (head D f u true true 1).placed, z - C ∈ P.placed →
      pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = c := by
  obtain ⟨cShort, hfirst⟩ := hshort
  obtain ⟨b₀, b₁, k₂, k₃, c, _, _, _, _, _, h⟩ :=
    third_entry_comparison_of_first_head D hS hB hlS f v hv n hg hlen cShort hfirst
  refine ⟨cShort + dotS ((head D f (v ++ [Digit.two]) true true 0).aff -
    (CorrectedLQ.affQ ((v ++ [Digit.two]) ++ [Digit.three]) false +
      q0Aff (v ++ [Digit.two]) .p1DMinus)) (vP2 (v ++ [Digit.two])) +
        b₁ - b₀ - k₃ + k₂ + c, ?_⟩
  exact h

end FLatticePaper.Tiles.LOppAltZeroTwoThirdTransport
