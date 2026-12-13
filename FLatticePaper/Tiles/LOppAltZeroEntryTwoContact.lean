import FLatticePaper.Tiles.LOppAltZeroUniformAnchor
import FLatticePaper.Tiles.LOppAltZeroFirstPeriodBands

/-! # The standard entry-two contact at an exit by one

The actual odd-register entry and the selected even row meet at a
phase-dependent pair of standard register corners. -/

namespace FLatticePaper.Tiles.LOppAltZeroEntryTwoContact

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open TileStepAssembly LCorrecProps SiteStrings CorrectedHeadHeights
open LOppAltZeroHeadTrace LOppAltZeroStemHeadFrame LOppAltZeroRegister

/-- The actual odd-register entry at index two of the even child. -/
def localEntryTwo (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  stdPiece (f v).tOdd (q0Off u .p1DMinus) (q0Aff u .p1DMinus)

/-- Entry two transported into the enclosing opposite standard entry. -/
def physicalEntryTwo (f : Word → JSlice) (v : Word) : Piece :=
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  stdPiece (f v).tOdd (CorrectedLQ.offQ w false + q0Off u .p1DMinus)
    (CorrectedLQ.affQ w false + q0Aff u .p1DMinus)

/-- The local odd and even register pieces are the actual entries two and
four. -/
theorem registered_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      (tEP D f u)[4]? = some (rowOne f u v) := by
  let u := v ++ [Digit.one]
  have hr : (regsAt u).2 = some v := (even_register_exits v).1
  have he := register_entries D f v Digit.one (by decide) v hr
  constructor
  · simpa only [localEntryTwo, show Digit.one ≠ Digit.two by decide, if_false] using he.2.2
  · exact he.1

/-- The physical entry two is read with one constant by the actual
opposite standard entry. -/
theorem entry_two_placed (D : JointData) (f : Word → JSlice) (v : Word)
    (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧
      ∃ T : ℤ, ∀ z ∈ (physicalEntryTwo f v).placed,
        pieceVal P z = pieceVal (physicalEntryTwo f v) z + T := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let R := physicalEntryTwo f v
  let p := localEntryTwo f v
  have hu : u.length < w.length := by simp [w]
  have hn : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hp : p ∈ tEP D f u := List.mem_of_getElem? (registered_entries D f v).1
  have hR : RespectsPieces (f u).tEven (tEP D f u) := ((hg u hu).1.2.2.1.2.1 hn).2.1
  obtain ⟨T, hT⟩ := LTransport.transport_val (f u).tEven (tEP D f u) hR p hp rfl P.off P.aff
  have hm : { p with off := p.off + P.off, aff := p.aff + P.aff } = R := by
    change stdPiece (f v).tOdd (q0Off u .p1DMinus + CorrectedLQ.offQ w false)
      (q0Aff u .p1DMinus + CorrectedLQ.affQ w false) = R
    simp only [R, physicalEntryTwo]
    congr 1 <;> abel
  refine ⟨(registered_entries D f v).1, T, fun z hz => ?_⟩
  have hz' : z - P.off ∈ p.placed := by
    rw [JointRot.mem_placed] at hz ⊢
    change z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ (f v).tOdd.dom at hz
    change z - P.off - q0Off u .p1DMinus ∈ (f v).tOdd.dom
    have e : z - P.off - q0Off u .p1DMinus =
        z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) := by
      dsimp [P, stdPiece]
      abel
    rw [e]
    exact hz
  have h := hT z hz'
  rw [hm] at h
  change pieceVal R z + T = pieceVal P z at h
  exact h.symm

/-- The odd corner and its even-register coordinate at the uniform
standard entry-two contact. -/
def contactOddCorner (v : Word) : Site :=
  let u := v ++ [Digit.one]
  if W1Odd u then vP1 u - ((0 : ℤ), (1 : ℤ)) else (1, 0)

/-- The local child contact of entry two with the selected even row. -/
def localContact (f : Word → JSlice) (v : Word) : Site :=
  (localEntryTwo f v).off + contactOddCorner v

/-- The actual standard-register pieces meet at their named corners, in
both the child and the enclosing physical frame. -/
theorem standard_entry_contact (D : JointData)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let q := localContact f v
    let z := q + P.off
    let rowCoord := if W1Odd u then vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ))
      else vQ2 u + ((1 : ℤ), (0 : ℤ))
    q - (localEntryTwo f v).off = contactOddCorner v ∧
      q - (rowOne f u v).off = rowCoord ∧
      q ∈ (localEntryTwo f v).placed ∧ q ∈ (rowOne f u v).placed ∧
      z ∈ (physicalEntryTwo f v).placed ∧ z ∈ (physicalRow f v).placed := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let q := localContact f v
  let z := q + P.off
  let rowCoord := if W1Odd u then vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ))
    else vQ2 u + ((1 : ℤ), (0 : ℤ))
  have hvlen : v.length < w.length := by simp [u, w]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hb : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  have hp := ConnectedAltL.stdCorners_fst' D f (below f u) u v (by rw [hr]) hb (hg v hvlen).1
  have he := ConnectedAltL.stdCorners_snd' D f (below f u) u v (by rw [hr]) hb (hg v hvlen).1
  rw [hr] at hp he
  change JointRot.StdCorners (below f u v).tOdd (vP1 u) (vP2 u) at hp
  change JointRot.StdCorners (below f u v).tEven (vQ1 u) (vQ2 u) at he
  rw [hb] at hp he
  have hOdd : contactOddCorner v ∈ (f v).tOdd.dom := by
    cases h : W1Odd u
    · simpa [contactOddCorner, u, h] using hp.c1
    · simpa [contactOddCorner, u, h] using hp.cXi
  have hEven : rowCoord ∈ (f v).tEven.dom := by
    cases h : W1Odd u
    · simpa [rowCoord, h] using he.cY1
    · have hcoord : vQ1 u + vQ2 u - ((0 : ℤ), (1 : ℤ)) =
          vQ1 u + vQ2 u + ((0 : ℤ), (-1 : ℤ)) := by abel
      simpa [rowCoord, h, hcoord] using he.cD1
  have hOddCoord : q - (localEntryTwo f v).off = contactOddCorner v := by
    dsimp [q, localContact]
    abel
  have hEvenCoord : q - (rowOne f u v).off = rowCoord := by
    change q0Off u .p1DMinus + contactOddCorner v - q0Off u .q1Plus = rowCoord
    have hcorner : contactOddCorner v =
        (if W1Odd u then vP1 u - ((0 : ℤ), (1 : ℤ)) else (1, 0)) := rfl
    rw [hcorner]
    cases h : W1Odd u
    · simp [q0Off, offsetQ0, rowCoord, h]
    · simp [q0Off, offsetQ0, rowCoord, h]
      abel
  have hqP : q ∈ (localEntryTwo f v).placed := by
    rw [JointRot.mem_placed]
    change q - (localEntryTwo f v).off ∈ (f v).tOdd.dom
    rwa [hOddCoord]
  have hqQ : q ∈ (rowOne f u v).placed := by
    rw [JointRot.mem_placed]
    change q - (rowOne f u v).off ∈ (f v).tEven.dom
    rwa [hEvenCoord]
  refine ⟨hOddCoord, hEvenCoord, hqP, hqQ, ?_, ?_⟩
  · rw [JointRot.mem_placed]
    change z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∈ (f v).tOdd.dom
    have eq : z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) =
        q - (localEntryTwo f v).off := by dsimp [z, P, localEntryTwo, stdPiece]; abel
    rw [eq, hOddCoord]
    exact hOdd
  · rw [JointRot.mem_placed]
    change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) ∈ (f v).tEven.dom
    have eq : z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) =
        q - (rowOne f u v).off := by dsimp [z, P, rowOne, stdPiece]; abel
    rw [eq, hEvenCoord]
    exact hEven

/-- The head and the transported entry two differ in affine factor by
the negative transverse factor of the preceding odd parent. -/
theorem head_entry_two_affine (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    (head D f u true true 1).aff - (physicalEntryTwo f v).aff = -aP2 v := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let R := physicalEntryTwo f v
  have hhead : H.aff - Q.aff = aP2 u :=
    LOppAltZeroActualPhaseTrace.head_row_affine_difference D f v hg
  have hplus : q0Aff u .q1Plus = 0 := by
    cases hp : W1Odd u <;> apply Prod.ext <;>
      simp [q0Aff, pairAffine, offsetA, hp]
  have hminus : q0Aff u .p1DMinus = aQ2 u := by
    cases hp : W1Odd u <;> apply Prod.ext <;>
      simp [q0Aff, pairAffine, offsetA, aQ2, hp]
  have hR : R.aff = Q.aff + aQ2 u := by
    change CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DMinus =
      (q0Aff u .q1Plus + CorrectedLQ.affQ (u ++ [Digit.three]) false) + aQ2 u
    rw [hplus, hminus]
    abel
  have hparents : aP2 u - aQ2 u = -aP2 v := by
    apply Prod.ext <;>
      simp [u, aP2, aQ2, parentsAt_append_singleton, Parents.step, Parents.current,
        Parents.combine, offsetA] <;> ring
  calc
    H.aff - R.aff = (H.aff - Q.aff) - aQ2 u := by rw [hR]; abel
    _ = aP2 u - aQ2 u := by rw [hhead]
    _ = -aP2 v := hparents

/-- The phase-dependent displacement from the transported entry-two
coordinate to the added-head coordinate. -/
def entryTwoHeadDisplacement (v : Word) : Site :=
  let u := v ++ [Digit.one]
  if W1Odd u then vQ2 u - vP1 u - vP2 u else vQ2 u + vQ1 u - vP2 u

/-- The entry-two and added-head frames have the explicit displacement. -/
theorem head_entry_two_offset (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (physicalEntryTwo f v).off - (head D f u true true 1).off = entryTwoHeadDisplacement v := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let Q := physicalRow f v
  let R := physicalEntryTwo f v
  have hrow := LOppAltZeroFirstPeriodBands.row_one_head_one_offset D f v
  change Q.off - H.off = (if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u) at hrow
  have hoff : R.off - Q.off = q0Off u .p1DMinus - q0Off u .q1Plus := by
    change CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DMinus -
      (q0Off u .q1Plus + CorrectedLQ.offQ (u ++ [Digit.three]) false) = _
    abel
  change R.off - H.off =
    (if W1Odd u then vQ2 u - vP1 u - vP2 u else vQ2 u + vQ1 u - vP2 u)
  calc
    R.off - H.off = (R.off - Q.off) + (Q.off - H.off) := by abel
    _ = _ := by
      rw [hoff, hrow]
      cases h : W1Odd u <;> simp [q0Off, offsetQ0, h] <;> abel

/-- The raw entry-two comparison in the odd-register coordinate. -/
theorem registered_value_difference (D : JointData) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    let H := head D f u true true 1
    let R := physicalEntryTwo f v
    let y := z - R.off
    pieceVal H z - pieceVal R z =
      (f v).aOdd.val (y + entryTwoHeadDisplacement v) - (f v).tOdd.val y - dotS (aP2 v) z := by
  let u := v ++ [Digit.one]
  let H := head D f u true true 1
  let R := physicalEntryTwo f v
  let y := z - R.off
  have hoff := head_entry_two_offset D f v
  have he : y + entryTwoHeadDisplacement v = z - H.off := by
    dsimp [y]
    rw [← hoff]
    abel
  have ha := head_entry_two_affine D f v hg
  have ho : H.odo = (f v).aOdd := head_odo D f v Digit.one (by decide) 1
  change pieceVal H z - pieceVal R z =
    (f v).aOdd.val (y + entryTwoHeadDisplacement v) - (f v).tOdd.val y - dotS (aP2 v) z
  rw [he]
  simp only [pieceVal, ho]
  change (f v).aOdd.val (z - H.off) + dotS H.aff z -
      ((f v).tOdd.val (z - R.off) + dotS R.aff z) = _
  have hdot : dotS H.aff z - dotS R.aff z = -dotS (aP2 v) z := by
    have h := congrArg (fun a : Site => dotS a z) ha
    simp only [dotS, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linarith only [h]
  linarith only [hdot]

/-- The shift of the second alternate band in the odd-register frame. -/
def alternateBandShift (v : Word) : Site :=
  vP2 v + (if W1Odd v then -vQ1 v else vQ1 v)

/-- Actual entry-two overlap sites lie in the ordinary odd band and in
one of the two phase-normalized alternate bands. -/
theorem actual_entry_two_support (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true 1
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let R := physicalEntryTwo f v
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧ (aEP D f w)[2]? = some P ∧
      ∀ z ∈ H.placed, z ∈ R.placed →
        let y := z - R.off
        y ∈ oddTile v ∧
          (CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0 (y + entryTwoHeadDisplacement v) ∨
            CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0
              (y + entryTwoHeadDisplacement v - alternateBandShift v)) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true 1
  let R := physicalEntryTwo f v
  have hvlen : v.length < w.length := by simp [u, w]
  have hodd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have halt : (f v).aOdd.dom = altOddT v := by
    obtain ⟨_, _, tile, _⟩ := (hg v hvlen).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
    exact had.trans (hB v).1
  have hr : (regsAt u).2 = some v := (even_register_exits v).1
  obtain ⟨heP, _, _⟩ := row_one_placed D f v Digit.one (by decide) hv v hr hg
  refine ⟨(registered_entries D f v).1, heP, ?_⟩
  intro z hzH hzR
  let y := z - R.off
  have hy : y ∈ oddTile v := by
    have h := JointRot.mem_placed.mp hzR
    change y ∈ (f v).tOdd.dom at h
    rwa [hodd] at h
  have hhead : z - H.off ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hzH
    rw [head_odo D f v Digit.one (by decide) 1, halt] at h
    exact h
  have hoff := head_entry_two_offset D f v
  have hcoord : y + entryTwoHeadDisplacement v = z - H.off := by
    dsimp [y]
    rw [← hoff]
    abel
  have haxes := AltParentSharedSites.axes_at v true
  have ha : vP1 v + vQ1 v = vQ1 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.2.1.symm
  have hb : vP2 v + vQ2 v = vP2 u := by
    simpa [u, CorrectedPlacementFrames.exit] using haxes.2.1.symm
  have mixed := CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false
  have hpoly := mixed (y + entryTwoHeadDisplacement v)
  change (y + entryTwoHeadDisplacement v ∈ altOddT v) ↔
    CorrectedCellsBands.Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 _ ∨
      CorrectedCellsBands.Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
        (_ - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [AltParentSharedSites.phase_at v] at hpoly
  have hmem : y + entryTwoHeadDisplacement v ∈ altOddT v := by rwa [hcoord]
  have hbands := hpoly.1 hmem
  refine ⟨hy, ?_⟩
  change CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0 (y + entryTwoHeadDisplacement v) ∨
    CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0
      (y + entryTwoHeadDisplacement v - alternateBandShift v)
  cases hp : W1Odd v <;> simpa [hp, alternateBandShift, ha, hb, sub_eq_add_neg] using hbands

/-- The entry-two value comparison is equivalent to one explicit scalar
identity, normalized by the same row constant and its actual corner contact. -/
theorem entry_two_scalar_reduction (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (hB : PaperAltBdry D) (hAnc : PaperAltAnc D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := head D f u true true
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := physicalRow f v
    let R := physicalEntryTwo f v
    let contact := localContact f v + P.off
    (tEP D f u)[2]? = some (localEntryTwo f v) ∧ (tEP D f u)[4]? = some (rowOne f u v) ∧
      (aEP D f w)[0]? = some L ∧ (aEP D f w)[2]? = some P ∧
      contact ∈ R.placed ∧ contact ∈ Q.placed ∧
      ∃ C K bQ bH : ℤ,
        K = C + (pieceVal Q contact - pieceVal R contact) + bQ - bH ∧
        (∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + bQ) ∧
        (∀ z ∈ (H 1).placed, pieceVal L z = pieceVal (H 1) z + bH) ∧
        (∀ z ∈ Q.placed, (z ∈ (physicalStem f v).placed ∨ z ∈ (H 0).placed ∨ z ∈ (H 1).placed) →
          pieceVal L z - pieceVal P z = C) ∧
        (∀ z ∈ (H 1).placed, z ∈ R.placed →
          let y := z - R.off
          y ∈ oddTile v ∧
            (CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0 (y + entryTwoHeadDisplacement v) ∨
              CorrectedCellsBands.Band (vQ1 u) (vP2 u) 0 0
                (y + entryTwoHeadDisplacement v - alternateBandShift v)) ∧
            (pieceVal L z - pieceVal P z = C ↔
              (f v).aOdd.val (y + entryTwoHeadDisplacement v) - (f v).tOdd.val y -
                dotS (aP2 v) z = K)) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := head D f u true true
  let L := outer f u true true
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := physicalRow f v
  let R := physicalEntryTwo f v
  let contact := localContact f v + P.off
  have hu : u.length < w.length := by simp [w]
  have hdef : EvenLDefined u := ⟨v, Digit.one, 0, by decide, by simp [u]⟩
  have hstrip : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hpre : ¬ IsBase (stripTrailing Digit.three u) := by
    rw [hstrip]
    exact CorrectedLDisjoint.not_base_snoc v Digit.one hv
  obtain ⟨he4, heL, heP, C, hC⟩ :=
    LOppAltZeroUniformAnchor.added_head_row_comparison D hS hA hB hAnc hlS f v hv hg
  obtain ⟨he2, bR, hR⟩ := entry_two_placed D f v hv hg
  have hreg : (regsAt u).2 = some v := (even_register_exits v).1
  obtain ⟨_, bQ, hQ⟩ := row_one_placed D f v Digit.one (by decide) hv v hreg hg
  have hi : 1 < 2 * (trailingCount Digit.three u + 1) - (if true then 0 else 1) := by
    simp [u, JointRot.trailingCount_snoc]
  obtain ⟨bH, hH⟩ := CorrectedBaseHeads.on_head D f u true true 1 hdef hpre (hg u hu).1 hi
  have hc := standard_entry_contact D f v hg
  have hcR : contact ∈ R.placed := hc.2.2.2.2.1
  have hcQ : contact ∈ Q.placed := hc.2.2.2.2.2
  have hQc : pieceVal P contact = pieceVal Q contact + bQ := hQ contact hcQ
  have hRc : pieceVal P contact = pieceVal R contact + bR := hR contact hcR
  have hsupport := actual_entry_two_support D hS hB f v hv hg
  refine ⟨he2, he4, heL, heP, hcR, hcQ,
    C, C + (pieceVal Q contact - pieceVal R contact) + bQ - bH, bQ, bH,
    rfl, hQ, hH, hC, ?_⟩
  intro z hzH hzR
  have hs := hsupport.2.2 z hzH hzR
  refine ⟨hs.1, hs.2, ?_⟩
  let y := z - R.off
  have hLz : pieceVal L z = pieceVal (H 1) z + bH := hH z hzH
  have hPz : pieceVal P z = pieceVal R z + bR := hR z hzR
  have hframe : pieceVal (H 1) z - pieceVal R z =
      (f v).aOdd.val (y + entryTwoHeadDisplacement v) - (f v).tOdd.val y - dotS (aP2 v) z :=
    registered_value_difference D f v hg z
  change pieceVal L z - pieceVal P z = C ↔
    (f v).aOdd.val (y + entryTwoHeadDisplacement v) - (f v).tOdd.val y - dotS (aP2 v) z =
      C + (pieceVal Q contact - pieceVal R contact) + bQ - bH
  constructor <;> intro h <;> linarith only [h, hLz, hPz, hQc, hRc, hframe]

end FLatticePaper.Tiles.LOppAltZeroEntryTwoContact
