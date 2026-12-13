import FLatticePaper.Tiles.LOppAltZeroTwoThirdTransport

/-! # The remaining second-entry overlap

The part outside the short correction and the third odd entry has a separate
comparison against the fourth, even-register entry after translation.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoSecondEntryValues

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoThirdTransport LOppAltZeroTwoFirstEven

/-- The second-entry overlap left after the short part and entry three. -/
def remainingEntryTwo (D : JointData) (f : Word → JSlice) (v : Word) : Set Site :=
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let L := outer f u true true
  let H := head D f u true true 1
  let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
    (q0Aff u .p1DMinus + aP2 u)
  {z | z ∈ H.placed ∧ z - C ∈ P₂.placed ∧
    z - L.off ∉ ((f u).lEven true false).dom ∧ z - C ∉ P₃.placed}

set_option maxHeartbeats 400000 in
/-- The opposite even child reads the actual fourth, even-register entry
with its full physical affine factor and one constant. -/
theorem fourth_entry_reading (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let qo := q0Off u .q1Plus
    let qa := q0Aff u .q1Plus
    let Q := stdPiece (f q).tEven qo qa
    ∃ c : ℤ, ∀ z, z - C ∈ Q.placed →
      (f u).tEven.val (z - C) + dotS a z =
        (f q).tEven.val (z - (C + qo)) + dotS (a + qa) z + c := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let qo := q0Off u .q1Plus
  let qa := q0Aff u .q1Plus
  let Q := stdPiece (f q).tEven qo qa
  have hu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hu).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  have hQ : Q ∈ TileStepAssembly.tEP D f u :=
    List.mem_of_getElem? (first_even_entry D f v q hq)
  obtain ⟨c, hc⟩ := hR.2 Q hQ
  refine ⟨c - dotS qa C, ?_⟩
  intro z hz
  have h := hc (z - C) hz (by simp [Q, stdPiece])
  change (f u).tEven.val (z - C) =
    (f q).tEven.val (z - C - qo) + dotS qa (z - C) + c at h
  change (f u).tEven.val (z - C) + dotS a z =
    (f q).tEven.val (z - (C + qo)) + dotS (a + qa) z + (c - dotS qa C)
  rw [show z - (C + qo) = z - C - qo by abel]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mul_sub, add_mul] at h ⊢
  linarith

set_option maxHeartbeats 400000 in
/-- On the remaining support, if translation by the odd-parent period lands
in entry four, the short constant is equivalent to the displayed increment
between the actual corrected odd and even-register readings. -/
theorem remaining_comparison_iff_increment (D : JointData) (f : Word → JSlice)
    (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    let po := q0Off u .p1DMinus
    let pa := q0Aff u .p1DMinus
    let qo := q0Off u .q1Plus
    let qa := q0Aff u .q1Plus
    let P₂ := stdPiece ((f v).lOdd true false) po pa
    let Q₄ := stdPiece (f q).tEven qo qa
    ∃ b₀ b₁ k₂ k₄ : ℤ,
      (∀ z ∈ H₀.placed, pieceVal (outer f u true true) z = pieceVal H₀ z + b₀) ∧
      (∀ z ∈ H₁.placed, pieceVal (outer f u true true) z = pieceVal H₁ z + b₁) ∧
      (∀ z, z - C ∈ P₂.placed →
        (f u).tEven.val (z - C) + dotS a z =
          ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + k₂) ∧
      (∀ z, z - C ∈ Q₄.placed →
        (f u).tEven.val (z - C) + dotS a z =
          (f q).tEven.val (z - (C + qo)) + dotS (a + qa) z + k₄) ∧
      ∀ z ∈ remainingEntryTwo D f v, (z - B) - C ∈ Q₄.placed →
        (pieceVal (outer f u true true) z -
            ((f u).tEven.val (z - C) + dotS a z) = cShort ↔
          ((f v).lOdd true false).val (z - (C + po)) + dotS (a + pa) z + k₂ -
              ((f q).tEven.val ((z - B) - (C + qo)) + dotS (a + qa) (z - B) + k₄) =
            dotS H₀.aff B + dotS (aP2 u) z + b₁ - b₀) := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let qo := q0Off u .q1Plus
  let qa := q0Aff u .q1Plus
  let P₂ := stdPiece ((f v).lOdd true false) po pa
  let Q₄ := stdPiece (f q).tEven qo qa
  have hu : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  obtain ⟨b₀, hb₀⟩ := first_head_reading D f v hv _ hg hu
  obtain ⟨b₁, hb₁⟩ := LOppAltZeroTwoThirdEntry.added_head_reading D f v hv _ hg hu
  obtain ⟨k₂, hk₂⟩ := second_entry_reading D f v hv _ hg hu
  obtain ⟨k₄, hk₄⟩ := fourth_entry_reading D f v q hv hq hg
  have hstride := first_heads_stride D f v
  change H₁.odo = H₀.odo ∧ H₁.off = H₀.off + B ∧ H₁.aff = H₀.aff + aP2 u at hstride
  have hnu : ¬ IsBase u := CorrectedSixCopyAlternates.nonbase_append v [Digit.two] hv
  have hR := (((hg u hu).1.2.2.1.2.1 hnu).2.1 :
    RespectsPieces (f u).tEven (TileStepAssembly.tEP D f u))
  have hQ : Q₄ ∈ TileStepAssembly.tEP D f u :=
    List.mem_of_getElem? (first_even_entry D f v q hq)
  refine ⟨b₀, b₁, k₂, k₄, hb₀, hb₁, hk₂, hk₄, ?_⟩
  intro z hz hzQ
  have hz₁ : z ∈ H₁.placed := hz.1
  have hzP : z - C ∈ P₂.placed := hz.2.1
  let z' := z - B
  have hz₀ : z' ∈ H₀.placed := by
    apply JointRot.mem_placed.mpr
    have hh := JointRot.mem_placed.mp hz₁
    rw [hstride.1, hstride.2.1] at hh
    have he : z' - H₀.off = z - (H₀.off + B) := by dsimp [z']; abel
    rwa [he]
  have hchild : z' - C ∈ (f u).tEven.dom := by
    rw [hR.1]
    exact JointGlue.mem_pieceUnion.mpr ⟨Q₄, hQ, hzQ⟩
  have hs := hshort z' hz₀ hchild
  have h₀ := hb₀ z' hz₀
  have h₁ := hb₁ z hz₁
  have h₂ := hk₂ z hzP
  have h₄ := hk₄ z' hzQ
  have hvH : pieceVal H₁ z = pieceVal H₀ z' + dotS H₀.aff B + dotS (aP2 u) z := by
    simp only [pieceVal, hstride.1, hstride.2.1, hstride.2.2]
    have he : z - (H₀.off + B) = z' - H₀.off := by dsimp [z']; abel
    rw [he]
    dsimp [z']
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_mul, mul_sub]
    ring
  dsimp [z'] at hs h₀ h₄ hvH
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_mul, mul_sub] at hs h₂ h₄ hvH ⊢
  constructor <;> intro h <;> linarith [h₀, h₁, hs, h₂, h₄, hvH, h]

end FLatticePaper.Tiles.LOppAltZeroTwoSecondEntryValues
