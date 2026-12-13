import FLatticePaper.Tiles.LOppAltZeroActualPhaseTrace

/-! # The row-to-odd contact at an exit by one

The actual added-head overlap determines a pair of even-register sites one
first period apart and an odd-register site in the first doubled copy. -/

namespace FLatticePaper.Tiles.LOppAltZeroRowOddContact

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights
open LOppAltZeroStemHeadFrame LOppAltZeroHeadTrace LOppAltZeroRegister

/-- The first odd-register piece in the even child at an exit by one. -/
def firstOdd (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).tOdd (q0Off u .p1DPlus) (q0Aff u .p1DPlus)

/-- The transverse translate of the first odd-register piece. -/
def secondOdd (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).tOdd (q0Off u .p1DPlus + vP2 u)
    (q0Aff u .p1DPlus + aP2 u)

/-- The first odd-register copy and the even row are actual entries. -/
theorem first_odd_and_row_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (tEP D f u)[0]? = some (firstOdd f v) ∧
      (tEP D f u)[4]? = some (rowOne f u v) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have he : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  constructor
  · simp [firstOdd, tEP, tileEvenPieces, ConnectedAltL.regs_snoc_one, regOdo, he, u]
  · exact (register_entries D f v Digit.one (by decide) v (by rw [hr])).1

/-- The transverse odd-register translate is the next actual entry. -/
theorem second_odd_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    (tEP D f (v ++ [Digit.one]))[1]? = some (secondOdd f v) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have he : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  simp [secondOdd, tEP, tileEvenPieces, hr, regOdo, he, u]

/-- Both actual entries have fixed readings by the same even child. -/
theorem first_odd_and_row_readings (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    ∃ cP cQ : ℤ,
      (∀ z ∈ (firstOdd f v).placed,
        (f u).tEven.val z = pieceVal (firstOdd f v) z + cP) ∧
      (∀ z ∈ (rowOne f u v).placed,
        (f u).tEven.val z = pieceVal (rowOne f u v) z + cQ) := by
  let u := v ++ [Digit.one]
  have hu : u.length < (u ++ [Digit.three]).length := by simp
  have hn : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hR : RespectsPieces (f u).tEven (tEP D f u) :=
    ((hg u hu).1.2.2.1.2.1 hn).2.1
  have he := first_odd_and_row_entries D f v
  obtain ⟨cP, hP⟩ := hR.2 (firstOdd f v) (List.mem_of_getElem? he.1)
  obtain ⟨cQ, hQ⟩ := hR.2 (rowOne f u v) (List.mem_of_getElem? he.2)
  refine ⟨cP, cQ, ?_, ?_⟩
  · intro z hz
    exact hP z hz (by simp [firstOdd, stdPiece])
  · intro z hz
    exact hQ z hz (by simp [rowOne, stdPiece])

/-- The odd transverse period and affine factor are independent of whether
the next exit is by one or by two. -/
theorem exit_transverse_periods (v : Word) :
    vP2 (v ++ [Digit.one]) = vP2 (v ++ [Digit.two]) ∧
      aP2 (v ++ [Digit.one]) = aP2 (v ++ [Digit.two]) := by
  have h₁ : (regsAt (v ++ [Digit.one])).1 = some v :=
    ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have h₂ : (regsAt (v ++ [Digit.two])).1 = some v :=
    ConnectedAltL.regs_pre_fst v Digit.two (by decide)
  have hp₁ := (JointRot.parents_of_regs (v ++ [Digit.one])).1 v h₁
  have hp₂ := (JointRot.parents_of_regs (v ++ [Digit.two])).1 v h₂
  constructor
  · simp only [vP2, ← hp₁, ← hp₂]
  · simp only [aP2, ← hp₁, ← hp₂]

/-- A single alternate-register period constant computes the difference of
the two physical head readings at every actual head contact. -/
theorem head_contact_period (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let H := head D f u true true
    ∃ Kalt : ℤ,
      (∀ y ∈ (f v).aOdd.dom, y + vP2 u ∈ (f v).aOdd.dom →
        (f v).aOdd.val (y + vP2 u) - (f v).aOdd.val y - dotS (aP2 u) y = Kalt) ∧
      (∀ z ∈ (H 0).placed, z ∈ (H 1).placed →
        pieceVal (H 0) z - pieceVal (H 1) z = Kalt - dotS (aP2 u) (H 1).off) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true
  have hs := head_stride D f v Digit.one (by decide) hg
  obtain ⟨Kalt, hK⟩ := hs.2.2.2
  refine ⟨Kalt, hK, ?_⟩
  intro z hz₀ hz₁
  exact AlternatePeriodComparison.placed_difference hK (H 0) (H 1)
    (head_odo D f v Digit.one (by decide) 0)
    (head_odo D f v Digit.one (by decide) 1) hs.1 hs.2.1 z hz₀ hz₁

/-- The standard odd register has a transverse period constant for the
same exit-one vector and affine factor as the alternate head. -/
theorem standard_odd_transverse_period (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    ∃ Kstd : ℤ, ∀ y ∈ (f v).tOdd.dom, y + vP2 u ∈ (f v).tOdd.dom →
      (f v).tOdd.val (y + vP2 u) - (f v).tOdd.val y - dotS (aP2 u) y = Kstd := by
  let u := v ++ [Digit.one]
  have hv : v.length < (u ++ [Digit.three]).length := by simp [u]
  have hr : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v Digit.one (by decide)
  have hp := ((JointRot.parents_of_regs u).1 v hr).symm
  have ht := WeakStepAssembly.translation_v2 _ _ _ _ (hg v hv).2.2.1.1
  change (parentsAt u).odd = (parentsAt v).current .odd at hp
  change ∃ Kstd : ℤ, ∀ y ∈ (f v).tOdd.dom, y + vP2 u ∈ (f v).tOdd.dom →
    (f v).tOdd.val (y + vP2 u) - (f v).tOdd.val y - dotS (aP2 u) y = Kstd
  simpa only [vP2, aP2, hp] using ht

/-- The first even period has zero increment under the family's zero-slope
normalization, whenever both register sites belong to the domain. -/
theorem even_register_first_period (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (x : Site) (hx : x ∈ (f v).tEven.dom)
    (hxW : x + vQ1 (v ++ [Digit.one]) ∈ (f v).tEven.dom) :
    (f v).tEven.val (x + vQ1 (v ++ [Digit.one])) = (f v).tEven.val x := by
  let u := v ++ [Digit.one]
  have hv : v.length < (u ++ [Digit.three]).length := by simp [u]
  have sl := JointRot.family_slopes D f v.length
    (fun l hl => (hg l (lt_of_le_of_lt hl hv)).1)
    (JointRot.baseSlopes_paper D hS hA) v le_rfl
  obtain ⟨β₀, hzero⟩ := sl.2.1
  obtain ⟨α, β, hnormal, hperiod, -⟩ := (hg v hv).2.2.1.2.1
  obtain ⟨hα, -⟩ := WeakStepAssembly.normal_unique (f v).tEven α 0 β β₀ hnormal hzero
  rw [hα] at hperiod
  have hW : vQ1 u = texV1Even (fracEven v) :=
    (LOppAltZeroUnshiftedHead.exit_even_axes v).1
  change ∀ y ∈ (f v).tEven.dom, y + texV1Even (fracEven v) ∈ (f v).tEven.dom →
    normed (f v).tEven 0 β (y + texV1Even (fracEven v)) = normed (f v).tEven 0 β y at hperiod
  rw [← hW] at hperiod
  have h := hperiod x hx hxW
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h
  linarith only [h]

/-- A common site in the odd and even register coordinates associated with
an added-head overlap. -/
def commonSite (D : JointData) (f : Word → JSlice) (v : Word) (x : Site) : Site :=
  let u := v ++ [Digit.one]
  let z := mulI x + oppositeOrigin u
  let r := z - (head D f u true true 1).off
  if W1Odd v then r - vQ1 u else r

/-- Every actual added-head overlap supplies both odd first-period sites
and both even first-period sites in a common coordinate system. -/
theorem actual_common_support (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let z := mulI x + oppositeOrigin u
    let s := commonSite D f v x
    (tEP D f u)[4]? = some (rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        s ∈ oddTile v ∧ s + vP1 u ∈ oddTile v ∧
          s + vP2 u ∈ evenTile v ∧ s + vP2 u + vQ1 u ∈ evenTile v) := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let z := mulI x + oppositeOrigin u
  let r := z - H.off
  have he := LOppAltZeroOddBandProjection.actual_head_support_by_phase D hS hB f v hv hg x
  refine ⟨he.1, he.2.1, ?_⟩
  intro hH hQ
  have hover := (LOppAltZeroFirstPeriodBands.actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hH, hQ⟩
  have hs := he.2.2 hH hQ
  change r ∈ altOddT v ∧
    (if W1Odd u then r + vP2 u + vQ1 u ∈ evenTile v
      else r + vP2 u - vQ1 u ∈ evenTile v) at hover
  cases hp : W1Odd v
  · have hu : W1Odd u = true := by
      simpa only [hp, Bool.not_false] using ConnectedAltL.W1Odd_snoc_one v
    simp only [hp, Bool.false_eq_true, if_false] at hs
    simp only [hu, if_true] at hover
    have ho := LOppAltZeroHeadSupport.reflected_head_support_iff D f v hp x
    have hc := LOppAltZeroUnshiftedHead.reflected_common_even_overlap v hv hu r hover.1 hover.2
    have ht : r ∈ oddTile v ∧ r + vP1 u ∈ oddTile v ∧
        r + vP2 u ∈ evenTile v ∧ r + vP2 u + vQ1 u ∈ evenTile v :=
      ⟨ho.1.1 hs.1, ho.2.1 hs.2, hc.2.1, hc.2.2⟩
    simpa only [commonSite, hp, Bool.false_eq_true, if_false] using ht
  · have hu : W1Odd u = false := by
      simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
    simp only [hp, if_true] at hs
    simp only [hu, Bool.false_eq_true, if_false] at hover
    have ho := (LOppAltZeroUnshiftedHead.direct_head_support_common_site D f v hp x).1 hs
    have hc := LOppAltZeroUnshiftedHead.direct_common_even_overlap v hv hu r hover.1 hover.2
    have ht : r - vQ1 u ∈ oddTile v ∧ r - vQ1 u + vP1 u ∈ oddTile v ∧
        r - vQ1 u + vP2 u ∈ evenTile v ∧
        r - vQ1 u + vP2 u + vQ1 u ∈ evenTile v :=
      ⟨ho.1, ho.2, hc.2.1, hc.2.2⟩
    simpa only [commonSite, hp, if_true] using ht

/-- The two even-register endpoints supplied by an actual overlap have the
same value under the zero-slope normalization. -/
theorem actual_even_endpoint_values (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let z := mulI x + oppositeOrigin u
    let s := commonSite D f v x
    z ∈ H.placed → z ∈ Q.placed →
      (f v).tEven.val (s + vP2 u + vQ1 u) = (f v).tEven.val (s + vP2 u) := by
  let u := v ++ [Digit.one]
  let s := commonSite D f v x
  dsimp only
  intro hH hQ
  have hs := (actual_common_support D hS hB f v hv hg x).2.2 hH hQ
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have he : (f v).tEven.dom = evenTile v :=
    CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have h₀ : s + vP2 u ∈ (f v).tEven.dom := by rw [he]; exact hs.2.2.1
  have h₁ : s + vP2 u + vQ1 u ∈ (f v).tEven.dom := by rw [he]; exact hs.2.2.2
  exact even_register_first_period D hS hA f v hg (s + vP2 u) h₀ h₁

/-- The translated row endpoint meets the first actual odd piece. -/
theorem actual_row_odd_contact (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let z := mulI x + oppositeOrigin u
    let s := commonSite D f v x
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    (tEP D f u)[0]? = some (firstOdd f v) ∧
      (tEP D f u)[4]? = some (rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      (z ∈ H.placed → z ∈ Q.placed →
        q ∈ (firstOdd f v).placed ∧ q + vP2 u ∈ (rowOne f u v).placed) := by
  let u := v ++ [Digit.one]
  let s := commonSite D f v x
  let q := if W1Odd v then s + vQ1 u else s + vP1 u
  have he := first_odd_and_row_entries D f v
  have hc := actual_common_support D hS hB f v hv hg x
  have hvlen : v.length < (u ++ [Digit.three]).length := by simp [u]
  have ho : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have heven : (f v).tEven.dom = evenTile v :=
    CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  refine ⟨he.1, he.2, hc.2.1, ?_⟩
  intro hH hQ
  have hs := hc.2.2 hH hQ
  change q ∈ (firstOdd f v).placed ∧ q + vP2 u ∈ (rowOne f u v).placed
  have hp := ConnectedAltL.W1Odd_snoc_one v
  cases h : W1Odd v
  · have hu : W1Odd u = true := by simpa only [h, Bool.not_false] using hp
    constructor
    · rw [JointRot.mem_placed]
      change q - q0Off u .p1DPlus ∈ (f v).tOdd.dom
      rw [ho]
      simpa [q, h, q0Off, offsetQ0, hu] using hs.2.1
    · rw [JointRot.mem_placed]
      change q + vP2 u - q0Off u .q1Plus ∈ (f v).tEven.dom
      rw [heven]
      have ha : s + vP1 u + vP2 u - vP1 u = s + vP2 u := by abel
      simpa [q, h, q0Off, offsetQ0, hu, ha] using hs.2.2.1
  · have hu : W1Odd u = false := by simpa only [h, Bool.not_true] using hp
    constructor
    · rw [JointRot.mem_placed]
      change q - q0Off u .p1DPlus ∈ (f v).tOdd.dom
      rw [ho]
      simpa [q, h, q0Off, offsetQ0, hu] using hs.1
    · rw [JointRot.mem_placed]
      change q + vP2 u - q0Off u .q1Plus ∈ (f v).tEven.dom
      rw [heven]
      have ha : s + vQ1 u + vP2 u = s + vP2 u + vQ1 u := by abel
      simpa [q, h, q0Off, offsetQ0, hu, ha] using hs.2.2.2

/-- The row endpoint and the translated odd entry share a physical site,
and their readings there use fixed constants of the same even child. -/
theorem actual_transverse_contact_readings (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let Q := physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    (tEP D f u)[1]? = some (secondOdd f v) ∧
      (tEP D f u)[4]? = some (rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      ∃ cP cQ : ℤ,
        (∀ y ∈ (secondOdd f v).placed,
          (f u).tEven.val y = pieceVal (secondOdd f v) y + cP) ∧
        (∀ y ∈ (rowOne f u v).placed,
          (f u).tEven.val y = pieceVal (rowOne f u v) y + cQ) ∧
        (∀ x : Site, let z := mulI x + oppositeOrigin u
          let s := commonSite D f v x
          let q := if W1Odd v then s + vQ1 u else s + vP1 u
          z ∈ H.placed → z ∈ Q.placed →
            q + vP2 u ∈ (secondOdd f v).placed ∧
              q + vP2 u ∈ (rowOne f u v).placed ∧
              pieceVal (secondOdd f v) (q + vP2 u) + cP =
                pieceVal (rowOne f u v) (q + vP2 u) + cQ) := by
  let u := v ++ [Digit.one]
  have hu : u.length < (u ++ [Digit.three]).length := by simp
  have hn : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hR : RespectsPieces (f u).tEven (tEP D f u) :=
    ((hg u hu).1.2.2.1.2.1 hn).2.1
  have he := first_odd_and_row_entries D f v
  have he' := second_odd_entry D f v
  have hc := actual_row_odd_contact D hS hB f v hv hg 0
  obtain ⟨cP, hP⟩ := hR.2 (secondOdd f v) (List.mem_of_getElem? he')
  obtain ⟨cQ, hQ⟩ := hR.2 (rowOne f u v) (List.mem_of_getElem? he.2)
  refine ⟨he', he.2, hc.2.2.1, cP, cQ, ?_, ?_, ?_⟩
  · intro y hy
    exact hP y hy (by simp [secondOdd, stdPiece])
  · intro y hy
    exact hQ y hy (by simp [rowOne, stdPiece])
  · intro x
    dsimp only
    intro hH hQ'
    let s := commonSite D f v x
    let q := if W1Odd v then s + vQ1 u else s + vP1 u
    have hcontact := (actual_row_odd_contact D hS hB f v hv hg x).2.2.2 hH hQ'
    have hodd : q + vP2 u ∈ (secondOdd f v).placed := by
      have hfirst := JointRot.mem_placed.mp hcontact.1
      change q - q0Off u .p1DPlus ∈ (f v).tOdd.dom at hfirst
      rw [JointRot.mem_placed]
      change q + vP2 u - (q0Off u .p1DPlus + vP2 u) ∈ (f v).tOdd.dom
      have heq : q + vP2 u - (q0Off u .p1DPlus + vP2 u) =
          q - q0Off u .p1DPlus := by abel
      rw [heq]
      exact hfirst
    have hrow := hcontact.2
    have hreadP := hP (q + vP2 u) hodd (by simp [secondOdd, stdPiece])
    have hreadQ := hQ (q + vP2 u) hrow (by simp [rowOne, stdPiece])
    exact ⟨hodd, hrow, hreadP.symm.trans hreadQ⟩

/-- The transverse row-to-odd contact and both phase anchors retain the
same head contact and first-head comparison constant. -/
theorem normalized_contact_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    (tEP D f u)[1]? = some (secondOdd f v) ∧
      (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      ∃ contact : Site, ∃ C K CD CR cP cQ Kalt Kstd : ℤ,
        contact ∈ (H 0).placed ∧ contact ∈ (H 1).placed ∧
        (∀ y ∈ (f v).aOdd.dom, y + vP2 u ∈ (f v).aOdd.dom →
          (f v).aOdd.val (y + vP2 u) - (f v).aOdd.val y - dotS (aP2 u) y = Kalt) ∧
        (∀ y ∈ (f v).tOdd.dom, y + vP2 u ∈ (f v).tOdd.dom →
          (f v).tOdd.val (y + vP2 u) - (f v).tOdd.val y - dotS (aP2 u) y = Kstd) ∧
        pieceVal (H 0) contact - pieceVal (H 1) contact =
          Kalt - dotS (aP2 u) (H 1).off ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 0).placed, z ∈ Q.placed →
          pieceVal (H 0) z - pieceVal Q z -
            (pieceVal (H 0) contact - pieceVal (H 1) contact) = K) ∧
        (∀ x : Site, W1Odd v = true →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              LOppAltZeroActualPhaseTrace.directHeight D f v 0 + CD = C)) ∧
        (∀ x : Site, W1Odd v = false →
          let z := mulI x + oppositeOrigin u
          z ∈ (H 1).placed → z ∈ Q.placed →
            (pieceVal (H 1) z - pieceVal Q z = K ↔
              LOppAltZeroActualPhaseTrace.reflectedHeight D f v 0 + 2 * CR = 2 * C)) ∧
        (∀ y ∈ (secondOdd f v).placed,
          (f u).tEven.val y = pieceVal (secondOdd f v) y + cP) ∧
        (∀ y ∈ (rowOne f u v).placed,
          (f u).tEven.val y = pieceVal (rowOne f u v) y + cQ) ∧
        (∀ x : Site, let z := mulI x + oppositeOrigin u
          let s := commonSite D f v x
          let q := if W1Odd v then s + vQ1 u else s + vP1 u
          z ∈ (H 1).placed → z ∈ Q.placed →
            q + vP2 u ∈ (secondOdd f v).placed ∧
              q + vP2 u ∈ (rowOne f u v).placed ∧
              pieceVal (secondOdd f v) (q + vP2 u) + cP =
                pieceVal (rowOne f u v) (q + vP2 u) + cQ) := by
  obtain ⟨he4, heL, heP, contact, C, K, CD, CR, hc₀, hc₁, hfirst, hanchor, hD, hR⟩ :=
    LOppAltZeroActualPhaseTrace.normalized_constant_anchor_reduction D hS hA hB hAnc f v hv hg
  obtain ⟨he1, _, _, cP, cQ, hP, hQ, hcontact⟩ :=
    actual_transverse_contact_readings D hS hB f v hv hg
  obtain ⟨Kalt, hperiod, hhead⟩ := head_contact_period D f v hg
  obtain ⟨Kstd, hstandard⟩ := standard_odd_transverse_period D f v hg
  exact ⟨he1, he4, heL, heP, contact, C, K, CD, CR, cP, cQ, Kalt, Kstd,
    hc₀, hc₁, hperiod, hstandard, hhead contact hc₀ hc₁, hfirst, hanchor, hD, hR,
    hP, hQ, hcontact⟩

end FLatticePaper.Tiles.LOppAltZeroRowOddContact
