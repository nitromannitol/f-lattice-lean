import FLatticePaper.Tiles.LOppAltZeroActualInterface
import FLatticePaper.Tiles.LOppAltZeroStemHeadFrame

/-! # Normalization of the added exit-one head

The contact of the two heads fixes the normalization of the added-head
comparison against the selected even-register piece. -/

namespace FLatticePaper.Tiles.LOppAltZeroAddedHeadNormalization

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadColumn CorrectedHeadHeights
open LOppAltZeroStemHeadFrame

/-- The first two physical heads share a site at a nonbase exit by one. -/
theorem physical_heads_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    ∃ z : Site, z ∈ (head D f u true true 0).placed ∧ z ∈ (head D f u true true 1).placed := by
  let u := v ++ [Digit.one]
  let O := evenOff u true true
  let P := LOppAltZeroContact.localHead D f u
  obtain ⟨z, _, _, _, _, _, _, hz₀, _, hz₁, _, _, _, _, _, _, _, _⟩ :=
    LOppAltZeroContact.first_heads_contact D f v Digit.one (by decide) hv hg
  have houter : outerAff u true true = 0 := (outer_dictionary u).2
  have h₀ := mem_translated_piece (P 0) O z hz₀
  have h₁ := mem_translated_piece (P 1) O z hz₁
  refine ⟨z + O, ?_, ?_⟩
  · change z + O ∈ (stdPiece (P 0).odo ((P 0).off + O)
      ((P 0).aff + outerAff u true true)).placed
    rw [houter, add_zero]
    exact h₀
  · change z + O ∈ (stdPiece (P 1).odo ((P 1).off + O)
      ((P 1).aff + outerAff u true true)).placed
    rw [houter, add_zero]
    exact h₁

/-- The row-one comparison for the added head is normalized by the
first-head row comparison and the contact between the two actual heads. -/
theorem normalized_added_head_reduction (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 1).placed, z ∈ Q.placed →
          (pieceVal L z - pieceVal P z = C ↔ pieceVal (H 1) z - pieceVal Q z = K)) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := physicalRow f v
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨heL, heP, C, hC⟩ := stem_head_row_comparison D f v hv hg
  have hr : (regsAt u).2 = some v := (LOppAltZeroRegister.even_register_exits v).1
  obtain ⟨_, T, hT⟩ := LOppAltZeroRegister.row_one_placed D f v Digit.one (by decide) hv v hr hg
  obtain ⟨b₀, hb₀⟩ := CorrectedBaseHeads.on_head D f u true true 0 hdef hpre (hg u hu).1 (by
    simp [u, JointRot.trailingCount_snoc])
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - if true then 0 else 1 := by
    simp [u, JointRot.trailingCount_snoc]
  obtain ⟨b₁, hb₁⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  obtain ⟨contact, hc₀, hc₁⟩ := physical_heads_contact D f v hv hg
  have hc : pieceVal (H 0) contact - pieceVal (H 1) contact = b₁ - b₀ := by
    have h₀ := hb₀ contact hc₀
    have h₁ := hb₁ contact hc₁
    linarith only [h₀, h₁]
  refine ⟨heL, heP, contact, C, C + T - b₁, hc₀, hc₁, hC, ?_, ?_⟩
  · intro z hzH hzQ
    have hL := hb₁ z hzH
    have hP := hT z hzQ
    change pieceVal L z = pieceVal (H 1) z + b₁ at hL
    change pieceVal P z = pieceVal Q z + T at hP
    change pieceVal L z - pieceVal P z = C ↔ pieceVal (H 1) z - pieceVal Q z = C + T - b₁
    constructor <;> intro h <;> linarith only [h, hL, hP]
  · intro z hzH hzQ
    have hL := hb₀ z hzH
    have hP := hT z hzQ
    have h := hC z hzQ (Or.inr hzH)
    change pieceVal L z = pieceVal (H 0) z + b₀ at hL
    change pieceVal P z = pieceVal Q z + T at hP
    change pieceVal L z - pieceVal P z = C at h
    change pieceVal (H 0) z - pieceVal Q z -
      (pieceVal (H 0) contact - pieceVal (H 1) contact) = C + T - b₁
    linarith only [hL, hP, h, hc]

/-- The actual added-head and row-one difference in the two inherited
register coordinates. -/
theorem registered_added_head_difference (D : JointData) (f : Word → JSlice) (v : Word) (z : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let t := LOppAltZeroActualInterface.interfaceShift v
    let y := z - t - AltParentSharedSites.headCorner v true
    pieceVal H z - pieceVal Q z =
      (f v).aOdd.val y -
        (f v).tEven.val (y + AltParentSharedSites.headCorner v true -
          LOppAltZeroActualInterface.standardOffset v) + dotS (aP2 u) z := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let t := LOppAltZeroActualInterface.interfaceShift v
  let y := z - t - AltParentSharedSites.headCorner v true
  have h := LOppAltZeroActualInterface.interface_value_difference D f v z
  change pieceVal H z - pieceVal Q z =
    ((f v).aOdd.val (z - t - AltParentSharedSites.headCorner v true) + dotS (aP2 u) (z - t)) -
      ((f v).tEven.val (z - t - LOppAltZeroActualInterface.standardOffset v) + dotS 0 (z - t)) +
        dotS (aP2 u) t at h
  have hy : y + AltParentSharedSites.headCorner v true - LOppAltZeroActualInterface.standardOffset v =
      z - t - LOppAltZeroActualInterface.standardOffset v := by dsimp [y]; abel
  have ha : dotS (aP2 u) (z - t) + dotS (aP2 u) t = dotS (aP2 u) z := by
    simp only [dotS, Prod.fst_sub, Prod.snd_sub]
    ring
  change pieceVal H z - pieceVal Q z = (f v).aOdd.val y -
    (f v).tEven.val (y + AltParentSharedSites.headCorner v true -
      LOppAltZeroActualInterface.standardOffset v) + dotS (aP2 u) z
  rw [hy]
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h
  simp only [dotS, Prod.fst_sub, Prod.snd_sub] at ha
  simp only [dotS, Prod.fst_sub, Prod.snd_sub] at h ⊢
  dsimp [y]
  linarith only [h, ha]

/-- The added-head comparison against the existing common constant is
exactly one inherited-register identity on its actual row-one interface. -/
theorem normalized_registered_reduction (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    let t := LOppAltZeroActualInterface.interfaceShift v
    (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 1).placed, z ∈ Q.placed →
          let y := z - t - AltParentSharedSites.headCorner v true
          (pieceVal L z - pieceVal P z = C ↔
            (f v).aOdd.val y -
              (f v).tEven.val (y + AltParentSharedSites.headCorner v true -
                LOppAltZeroActualInterface.standardOffset v) + dotS (aP2 u) z = K)) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) := by
  obtain ⟨heL, heP, contact, C, K, hc₀, hc₁, hfirst, hnorm, hanchor⟩ :=
    normalized_added_head_reduction D f v hv hg
  refine ⟨heL, heP, contact, C, K, hc₀, hc₁, hfirst, ?_, hanchor⟩
  intro z hzH hzQ
  have h := hnorm z hzH hzQ
  have hframe := registered_added_head_difference D f v z
  rw [hframe] at h
  exact h

end FLatticePaper.Tiles.LOppAltZeroAddedHeadNormalization
