import FLatticePaper.Tiles.LOppAltZeroTwoMatchedContact
import FLatticePaper.Tiles.LOppAltZeroTwoThirdContacts

/-! # Transport with matched contact normalizations

The same correction constant occurs at the donor contact and on the
third-entry overlap. The remaining difference is expressed by the two
register-period constants.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoMatchedTransport

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoMatchedContact LOppAltZeroTwoThirdContacts LOppAltZeroTwoThirdTransport

set_option maxHeartbeats 400000 in
/-- The contact and every entry-three overlap use one correction constant;
the comparison residual is the difference of the two period increments. -/
theorem matched_transport (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length)
    (cShort : ℤ)
    (hshort : let u := v ++ [Digit.two]
      let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
      let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
      ∀ z ∈ (head D f u true true 0).placed, z - C ∈ (f u).tEven.dom →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) = cShort)
    (hcontact : ∃ z, z ∈ (head D f (v ++ [Digit.two]) true true 0).placed ∧
      z ∈ (head D f (v ++ [Digit.two]) true true 1).placed) :
    let u := v ++ [Digit.two]
    let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let B := vP2 u
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
    let po := q0Off u .p1DMinus
    let pa := q0Aff u .p1DMinus
    let H₀ := head D f u true true 0
    let H₁ := head D f u true true 1
    let P₃ := stdPiece (f v).tOdd (po + B) (pa + aP2 u)
    ∃ c Kalt Kstd : ℤ,
      t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val t = (f v).tOdd.val t + c ∧
      t + B ∈ ((f v).lOdd true false).dom ∧ t + B ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val (t + B) = (f v).tOdd.val (t + B) + c ∧
      (∀ x ∈ (f v).aOdd.dom, x + B ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + B) - (f v).aOdd.val x - dotS (aP2 u) x = Kalt) ∧
      (∀ x ∈ (f v).tOdd.dom, x + B ∈ (f v).tOdd.dom →
        (f v).tOdd.val (x + B) - (f v).tOdd.val x - dotS (aP2 u) x = Kstd) ∧
      (∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        let x := z - (C + (po + B))
        x ∈ ((f v).lOdd true false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd true false).val x = (f v).tOdd.val x + c) ∧
      ∀ z ∈ H₁.placed, z - C ∈ P₃.placed →
        pieceVal (outer f u true true) z - ((f u).tEven.val (z - C) + dotS a z) =
          cShort + (dotS (H₀.aff - (a + pa)) B + Kalt - Kstd +
            dotS (aP2 u) (C + po - H₀.off)) := by
  dsimp only
  let u := v ++ [Digit.two]
  let t : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
  let B := vP2 u
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let a := CorrectedLQ.affQ (u ++ [Digit.three]) false
  let po := q0Off u .p1DMinus
  let pa := q0Aff u .p1DMinus
  let H₀ := head D f u true true 0
  let H₁ := head D f u true true 1
  let P₃ := stdPiece (f v).tOdd (po + B) (pa + aP2 u)
  have hlen : u.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp [u]
  obtain ⟨c, htL, htT, htV, htBL, htBT, htBV, hc⟩ :=
    matched_contact D hS hB hlS f v hv _ hg hlen
  obtain ⟨b₀, b₁, k₂, k₃, hb₀, hb₁, hk₂, hk₃, _, hcmp⟩ :=
    third_entry_comparison_with_correction D f v hv _ hg hlen cShort hshort c hc
  obtain ⟨Kalt, halt, hhead⟩ := head_increment D f v hg b₀ b₁ hb₀ hb₁ hcontact
  obtain ⟨Kstd, hstd, hrow⟩ := row_increment D f v hg k₂ k₃ c hk₂ hk₃ t htT htBT htBL htBV
  have hstride := first_heads_stride D f v
  have hoff : H₁.off = H₀.off + B := hstride.2.1
  have hhead' : b₁ - b₀ = Kalt - dotS (aP2 u) (H₀.off + B) := by
    change b₁ - b₀ = Kalt - dotS (aP2 u) H₁.off at hhead
    rwa [hoff] at hhead
  have hres := residual_of_matched_increments H₀.off H₀.aff (a + pa) B C po (aP2 u)
    b₀ b₁ k₂ k₃ c Kalt Kstd hhead' hrow
  refine ⟨c, Kalt, Kstd, htL, htT, htV, htBL, htBT, htBV, halt, hstd, hc, ?_⟩
  intro z hz hp
  have h := hcmp z hz hp
  linarith only [h, hres]

end FLatticePaper.Tiles.LOppAltZeroTwoMatchedTransport
