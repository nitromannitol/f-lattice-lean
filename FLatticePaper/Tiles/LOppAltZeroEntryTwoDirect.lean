import FLatticePaper.Tiles.LOppAltZeroEntryTwoIncrement

/-! # The direct entry-two first-period comparison

The inherited alternate first-period law reduces the full direct overlap
to its actual zero-coordinate anchor. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoDirect

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps CorrectedHeadHeights SiteStrings
open LOppAltZeroEntryTwoContact LOppAltZeroEntryTwoIncrement

/-- The inherited alternate odd first period has a single increment on
all supported pairs of points. -/
theorem alternate_first_period (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    ∃ J : ℤ, ∀ x ∈ (f v).aOdd.dom,
      x + vP1 (v ++ [Digit.one]) ∈ (f v).aOdd.dom →
        (f v).aOdd.val (x + vP1 (v ++ [Digit.one])) - (f v).aOdd.val x = J := by
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hp : LatticeSelfCompatible (f v).aOdd (vP1 (v ++ [Digit.one])) 0 := by
    have h := (hg v hvlen).2.2.2.2.2.1.1
    change LatticeSelfCompatible (f v).aOdd (texV1Odd (fracOdd v)) 0 at h
    rw [LOppAltZeroHeadSupport.head_first_period] at h
    exact h
  obtain ⟨J, hJ⟩ := hp
  refine ⟨J, fun x hx hxA => ?_⟩
  have h := hJ x hx hxA
  simpa only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] using h

/-- In the direct phase, the actual first-period increment is equal at
every overlap point and at the zero-coordinate anchor. -/
theorem direct_increment_constant (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let R := physicalEntryTwo f v
    let S := altOffsetS v
    let A := vP1 u
    R.off ∈ H.placed ∧ R.off ∈ R.placed ∧
      ∀ z ∈ H.placed, z ∈ R.placed →
        (f v).aOdd.val (z - R.off + S + A) - (f v).aOdd.val (z - R.off + S) =
          (f v).aOdd.val (S + A) - (f v).aOdd.val S := by
  let u := v ++ [Digit.one]
  let R := physicalEntryTwo f v
  let S := altOffsetS v
  let A := vP1 u
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hanchor, hdir, _⟩ :=
    normalized_phase_increments D hS hA hB hAnc hlS f v hv hg
  obtain ⟨hzH, hzR⟩ := hanchor hp
  obtain ⟨J, hJ⟩ := alternate_first_period D f v hg
  have hzero := hdir R.off hzH hzR hp
  have hSdom : S ∈ (f v).aOdd.dom := by
    have h := hzero.1
    change R.off - R.off + S ∈ (f v).aOdd.dom at h
    simpa only [sub_self, zero_add] using h
  have hSA : S + A ∈ (f v).aOdd.dom := by
    have h := hzero.2.1
    change R.off - R.off + S + A ∈ (f v).aOdd.dom at h
    simpa only [sub_self, zero_add] using h
  have h₀ := hJ S hSdom hSA
  refine ⟨hzH, hzR, ?_⟩
  intro z hzH' hzR'
  let x := z - R.off + S
  have hsite := hdir z hzH' hzR' hp
  have hx : x ∈ (f v).aOdd.dom := hsite.1
  have hxA : x + A ∈ (f v).aOdd.dom := hsite.2.1
  have h := hJ x hx hxA
  exact h.trans h₀.symm

/-- The full direct entry-two comparison is equivalent to the same-
constant comparison at the actual zero-coordinate anchor. -/
theorem direct_anchor_only (D : JointData)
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
          pieceVal L R.off - pieceVal P R.off = C) := by
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hreduce⟩ :=
      normalized_direct_anchor_reduction D hS hA hB hAnc hlS f v hv hg hp
  have hconst := direct_increment_constant D hS hA hB hAnc hlS f v hv hg hp
  refine ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, ?_⟩
  constructor
  · intro hall
    exact (hreduce.1 hall).1
  · intro hanchor
    exact hreduce.2 ⟨hanchor, hconst.2.2⟩

/-- In the direct phase the standard contact is one step from the odd
origin and is the preceding even register's upper corner. -/
theorem direct_contact_coordinates (f : Word → JSlice) (v : Word)
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let R := physicalEntryTwo f v
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let contact := localContact f v + CorrectedLQ.offQ w false
    contact = R.off + ((1 : ℤ), (0 : ℤ)) ∧
      contact - Q.off - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ)) := by
  let u := v ++ [Digit.one]
  have hu : W1Odd u = false := by
    simpa only [hp, Bool.not_true] using ConnectedAltL.W1Odd_snoc_one v
  have hperiod : vQ2 u = vQ2 v + (2 : ℤ) • vP2 v := by
    have haxes := AltParentSharedSites.axes_at v true
    have hq : vQ2 u = vP2 v + vP2 v + vQ2 v := by
      simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.2
    rw [hq, two_smul]
    abel
  have hcorner : contactOddCorner v = ((1 : ℤ), (0 : ℤ)) := by
    change (if W1Odd u then vP1 u - ((0 : ℤ), (1 : ℤ)) else (1, 0)) = (1, 0)
    simp only [hu, Bool.false_eq_true, if_false]
  have hodd : q0Off u .p1DMinus = vQ2 u := by
    simp [q0Off, offsetQ0, hu]
  have heven : q0Off u .q1Plus = 0 := by
    simp [q0Off, offsetQ0, hu]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  change localContact f v + C = (physicalEntryTwo f v).off + ((1 : ℤ), (0 : ℤ)) ∧
    localContact f v + C - (LOppAltZeroStemHeadFrame.physicalRow f v).off -
      (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ))
  constructor
  · change (q0Off u .p1DMinus + contactOddCorner v) + C =
      (C + q0Off u .p1DMinus) + ((1 : ℤ), (0 : ℤ))
    rw [hcorner]
    abel
  · change (q0Off u .p1DMinus + contactOddCorner v) + C -
      (q0Off u .q1Plus + C) - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ))
    rw [hcorner, hodd, heven, hperiod]
    abel

/-- The old even-register corner reached by the direct standard contact
belongs to the actual preceding register odometer. -/
theorem direct_old_even_corner (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    vQ2 v + ((1 : ℤ), (0 : ℤ)) ∈
      (regOdo D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
        (regsAt v).2 false).dom := by
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  exact (JointRot.stdCorners_reg D f v hv
    (fun x hx => (hg x (lt_trans hx hvlen)).1)).2.cY1

/-- The entry-two value increment from its origin to the direct contact
is its physical horizontal affine coefficient. -/
theorem direct_entry_two_unit_increment (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let R := physicalEntryTwo f v
    pieceVal R (R.off + ((1 : ℤ), (0 : ℤ))) - pieceVal R R.off = R.aff.1 := by
  let R := physicalEntryTwo f v
  have hvlen : v.length < (((v ++ [Digit.one]) ++ [Digit.three]).length) := by simp
  have hslope := (JointRot.family_slopes D f v.length
    (fun x hx => (hg x (lt_of_le_of_lt hx hvlen)).1)
    (JointRot.baseSlopes_paper D hS hA) v le_rfl).1
  obtain ⟨b, hb⟩ := hslope
  have hzero := (hb (0 : Site) (JointRot.shape_00 ZTile.one)).2
  have hone := (hb ((1 : ℤ), (0 : ℤ)) (JointRot.shape_10 ZTile.one)).2
  norm_num [normed, dotS, zTileOdo, oneOdometer] at hzero hone
  have hne : (0 : Site) ≠ ((0 : ℤ), (1 : ℤ)) := by decide
  simp only [hne, if_false] at hzero
  have hval : (f v).tOdd.val ((1 : ℤ), (0 : ℤ)) - (f v).tOdd.val 0 = 0 := by
    linarith only [hzero, hone]
  have honecoord : R.off + ((1 : ℤ), (0 : ℤ)) - R.off = ((1 : ℤ), (0 : ℤ)) := by abel
  have hzerocoord : R.off - R.off = (0 : Site) := sub_self _
  change (f v).tOdd.val (R.off + ((1 : ℤ), (0 : ℤ)) - R.off) +
      dotS R.aff (R.off + ((1 : ℤ), (0 : ℤ))) -
      ((f v).tOdd.val (R.off - R.off) + dotS R.aff R.off) = R.aff.1
  rw [honecoord, hzerocoord]
  simp only [dotS, Prod.fst_add, Prod.snd_add, add_zero]
  linarith only [hval]

/-- The row contact is read by the actual second even-register copy in
the preceding standard tile, with its own single reading constant. -/
theorem direct_old_even_contact (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length))
    (hp : W1Odd v = true) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let contact := localContact f v + CorrectedLQ.offQ w false
    let E := stdPiece
      (regOdo D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
        (regsAt v).2 false) (q0Off v .q1Minus) (q0Aff v .q1Minus)
    (tEP D f v)[5]? = some E ∧ contact - Q.off ∈ E.placed ∧
      ∃ T : ℤ, ∀ x ∈ E.placed, (f v).tEven.val x = pieceVal E x + T := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let contact := localContact f v + CorrectedLQ.offQ w false
  let E := stdPiece
    (regOdo D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
      (regsAt v).2 false) (q0Off v .q1Minus) (q0Aff v .q1Minus)
  have hvlen : v.length < w.length := by simp [u, w]
  have he : (tEP D f v)[5]? = some E := by simp [tEP, tileEvenPieces, E]
  have hoff : E.off = (2 : ℤ) • vP2 v := by
    simp [E, stdPiece, q0Off, offsetQ0, hp, two_smul]
  have hcorner := (direct_contact_coordinates f v hp).2
  have hmem : contact - Q.off ∈ E.placed := by
    rw [JointRot.mem_placed]
    change contact - Q.off - E.off ∈
      (regOdo D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
        (regsAt v).2 false).dom
    rw [hoff, hcorner]
    exact direct_old_even_corner D f v hv hg
  have hR : RespectsPieces (f v).tEven (tEP D f v) :=
    ((hg v hvlen).1.2.2.1.2.1 hv).2.1
  obtain ⟨T, hT⟩ := hR.2 E (List.mem_of_getElem? he)
  refine ⟨he, hmem, T, ?_⟩
  intro x hx
  have h := hT x hx (by simp [E, stdPiece])
  simpa only [pieceVal] using h

/-- The direct overlap is reduced to the actual head-origin and
row-contact readings, retaining the original row comparison constant. -/
theorem direct_contact_scalar (D : JointData)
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
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      R.off ∈ (H 1).placed ∧ R.off ∈ R.placed ∧
      contact = R.off + ((1 : ℤ), (0 : ℤ)) ∧
      contact - Q.off - (2 : ℤ) • vP2 v = vQ2 v + ((1 : ℤ), (0 : ℤ)) ∧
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
          pieceVal (H 1) R.off - pieceVal Q contact = C + bQ - bH - R.aff.1) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  obtain ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, C, K, bQ, bH, d,
    hK, hQ, hH, hC, hleft, hreduce⟩ :=
      direct_anchor_only D hS hA hB hAnc hlS f v hv hg hp
  obtain ⟨hc, hcorner⟩ := direct_contact_coordinates f v hp
  obtain ⟨_, T, hT⟩ := entry_two_placed D f v hv hg
  have hunit := direct_entry_two_unit_increment D hS hA f v hg
  change pieceVal R (R.off + ((1 : ℤ), (0 : ℤ))) - pieceVal R R.off = R.aff.1 at hunit
  have hdelta : pieceVal R contact - pieceVal R R.off = R.aff.1 := by
    change contact = R.off + ((1 : ℤ), (0 : ℤ)) at hc
    rw [hc]
    exact hunit
  have hQc := hQ contact hcQ
  have hRc := hT contact hcR
  have hR0 := hT R.off hzR
  have hH0 := hH R.off hzH
  refine ⟨he2, he4, heL, heP, hcR, hcQ, hzH, hzR, hc, hcorner,
    C, K, bQ, bH, d, hK, hQ, hH, hC, hleft, ?_⟩
  constructor
  · intro hall
    have hanchor := hreduce.1 hall
    linarith only [hanchor, hdelta, hQc, hRc, hR0, hH0]
  · intro hscalar
    apply hreduce.2
    linarith only [hscalar, hdelta, hQc, hRc, hR0, hH0]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoDirect
