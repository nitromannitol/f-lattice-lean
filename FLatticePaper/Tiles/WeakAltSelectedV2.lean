import FLatticePaper.Tiles.AltLatticeCorrE
import FLatticePaper.Tiles.AltLatticeOddWWrap
import FLatticePaper.Tiles.WeakAltSelectedRespects
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.ReflectedCoverConverse

/-! The second generator for the corrected even weak alternate on its selected horizontal sites. -/

namespace FLatticePaper.Tiles.WeakAltSelectedV2

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (shift mem_shift stateAt IsBase evenTile)
open FLatticePaper.Tiles.SurgicalAltTiles (altEvenTile)
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SiteInduction (InH curE)
open FLatticePaper.Tiles.WeakAltReflectedUse (keptOffset)
open FLatticePaper.Tiles.WeakAltCoherentHalfTurn (placedOffset)
open FLatticePaper.Tiles.WeakAltSelectedRespects

set_option maxHeartbeats 400000 in
/-- The source and reflected target lie in the parent overlap along its second vector. -/
theorem parent_bottom_contacts (u : Word) (hw : ¬ IsBase (u ++ [Digit.three])) (y : Site)
    (hy : y ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hyv : y + texV2 (curE (u ++ [Digit.three])) ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let offP := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
    let offM := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) +
      (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
    let z := y - offP
    let z' := y + texV2 (curE w) - offM
    z ∈ (stateAt w).tEven ∧ z + texV2 (parentsAt w).even ∈ (stateAt w).tEven ∧
      AltGlueOdd.Cq w - z' ∈ (stateAt w).tEven ∧
        AltGlueOdd.Cq w - z' + texV2 (parentsAt w).even ∈ (stateAt w).tEven := by
  dsimp only []
  obtain ⟨-, ⟨k2', k3'⟩, -, hmq⟩ := AltItem5.parent_hyps hw
  obtain ⟨-, -, -, -, -, hqe, hdet⟩ := AltPieces.parents_facts hw
  obtain ⟨hK, hJ⟩ := AltLatticeCorrE.classify_V3 u hw y hy hyv
  have hz1 : InH (parentsAt (u ++ [Digit.three])).even (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))) := by rw [mem_shift] at hK; exact (AltGlueOdd.mem_tEven_iff hw _).1 hK
  have hz2 : InH (parentsAt (u ++ [Digit.three])).even (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)) := by rw [mem_shift] at hJ; exact (AltGlueOdd.mem_tEven_iff hw _).1 hJ
  have hdiff : y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2) - (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))) = texV2 (parentsAt (u ++ [Digit.three])).even +
      (if phase (u ++ [Digit.three]) = 1 then texV1Odd (parentsAt (u ++ [Digit.three])).odd - texV1Even (parentsAt (u ++ [Digit.three])).even else texV1Even (parentsAt (u ++ [Digit.three])).even - texV1Odd (parentsAt (u ++ [Digit.three])).odd) := by
    rcases AltBounds.phase_cases (u ++ [Digit.three]) with ⟨ho, hph⟩ | ⟨ho, hph⟩ <;> simp only [hph] <;> norm_num <;>
      ext <;> simp [altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts, JointFamily.vP1, JointFamily.vP2, JointFamily.vQ1, JointFamily.vQ2, texV1Odd, texV1Even, texV2, curE, Parents.current, Parents.combine, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Bool.false_eq_true, W1Odd, ho] <;> ring
  have ht : SiteInduction.tCo (parentsAt (u ++ [Digit.three])).even (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)) = SiteInduction.tCo (parentsAt (u ++ [Digit.three])).even (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))) -
      SiteInduction.tOf (parentsAt (u ++ [Digit.three])).even - 2 := by
    have e : y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2) = (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))) + (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2) - (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus)))) := by abel
    rw [e, hdiff]
    rcases AltBounds.phase_cases (u ++ [Digit.three]) with ⟨-, hph⟩ | ⟨-, hph⟩ <;> rw [hph] at hdet <;> simp only [hph] at hdet ⊢ <;>
      norm_num at hdet ⊢ <;>
      simp only [SiteInduction.tCo, SiteInduction.tOf, texV1Odd, texV1Even, texV2, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> linarith
  have hpar : ((y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)).1 + (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)).2) % 2 = ((y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))).1 + (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))).2) % 2 := by
    have e : y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2) = (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus))) + (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2) - (y - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Plus)))) := by abel
    rw [e, hdiff]
    rcases AltBounds.phase_cases (u ++ [Digit.three]) with ⟨-, hph⟩ | ⟨-, hph⟩ <;> simp only [hph] <;> norm_num <;>
      simp only [texV1Odd, texV1Even, texV2] <;> omega
  have cc := AltLatticeOddW.contact_c_facts (parentsAt (u ++ [Digit.three])).even.num (parentsAt (u ++ [Digit.three])).even.den ⟨k2', k3'⟩ hqe hmq _ _ hz1 hz2 ht hpar
  have hr1 : AltGlueOdd.Cq (u ++ [Digit.three]) - (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)) ∈ (stateAt (u ++ [Digit.three])).tEven := by
    rw [AltGlueOdd.mem_tEven_iff hw, AltLatticeOddWMain.Cq_eq hw, ← AltItem4.refl_eq]; exact EncUpper.inH_refl _ _ hz2
  have hr2 : AltGlueOdd.Cq (u ++ [Digit.three]) - (y + texV2 (curE (u ++ [Digit.three])) - (altOff (u ++ [Digit.three]) (SurgicalAlt.altQ0Coeff (W1Odd (u ++ [Digit.three])) .dsQ1Minus) + (SurgicalDict.altShifts (W1Odd (u ++ [Digit.three])) (vP2 (u ++ [Digit.three])) (vQ1 (u ++ [Digit.three]))).2)) + texV2 (parentsAt (u ++ [Digit.three])).even ∈ (stateAt (u ++ [Digit.three])).tEven := by
    rw [AltGlueOdd.mem_tEven_iff hw, AltLatticeOddWMain.Cq_eq hw]; exact cc.2
  exact ⟨(AltGlueOdd.mem_tEven_iff hw _).2 hz1,
    (AltGlueOdd.mem_tEven_iff hw _).2 cc.1, hr1, hr2⟩

/-- The second-vector overlap uses the horizontal sides prescribed for the two partial copies. -/
theorem parent_horizontal_contacts (u : Word) (hw : ¬ IsBase (u ++ [Digit.three])) (y : Site)
    (hy : y ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hyv : y + texV2 (curE (u ++ [Digit.three])) ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let offP := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
    let offM := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) +
      (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
    let z := y - offP
    let z' := y + texV2 (curE w) - offM
    z ∈ placedSites (hStringAt (SiteStrings.hWordOf u true) 0) ∧
      z' ∈ placedSites (hRevStringAt (SiteStrings.hWordOf u true).reverse
        (lastPosOf (vRevStringAt (SiteStrings.vWordOf u true).reverse 0))) := by
  let w := u ++ [Digit.three]
  let offP := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  let offM := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) +
    (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
  let z := y - offP
  let z' := y + texV2 (curE w) - offM
  have hT := Standard.tEven_snoc_three u
  have hq : (parentsAt w).even = StandardClause.fracEven u := by
    dsimp [w, StandardClause.fracEven]
    rw [parentsAt_append_singleton]
    rfl
  have hc : AltGlueOdd.Cq w = SiteStrings.halfTurnCentre (evenTile u) := by
    rw [StdHalfTurnCentre.stdCentre_even]
    simp only [AltGlueOdd.Cq, hq]
  have h := parent_bottom_contacts u hw y hy hyv
  change z ∈ (stateAt w).tEven ∧ z + texV2 (parentsAt w).even ∈ (stateAt w).tEven ∧
      AltGlueOdd.Cq w - z' ∈ (stateAt w).tEven ∧
        AltGlueOdd.Cq w - z' + texV2 (parentsAt w).even ∈ (stateAt w).tEven at h
  rw [hT, hq, hc] at h
  have bottom (x : Site) (hx : x ∈ evenTile u) (hX : x + texV2 (StandardClause.fracEven u) ∈ evenTile u) :
      x ∈ placedSites (hStringAt (SiteStrings.hWordOf u true) 0) := by
    have hb := OverlapSides.even_bottom_of_overlap u x hx (by rwa [sub_neg_eq_add])
    exact (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).2
      (HorizontalSides.bottom_covered_even u x hb)
  exact ⟨bottom z h.1 h.2.1, (ReflectedCoverConverse.hRev_halfTurn_even u z').2
    (bottom _ h.2.2.1 h.2.2.2)⟩

/-- Both endpoints of a second-vector edge lie on the selected horizontal marks. -/
theorem selected_overlap_endpoints (u u2 : Word) (hu2 : u2 = u)
    (hw : ¬ IsBase (u ++ [Digit.three])) (y : Site)
    (hy : y ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hyv : y + texV2 (curE (u ++ [Digit.three])) ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    qForward (u ++ [Digit.three]) u2 y ∧
      qReverse (u ++ [Digit.three]) u2 (y + texV2 (curE (u ++ [Digit.three]))) := by
  subst u2
  let w := u ++ [Digit.three]
  let V := texV2 (curE w)
  let offP := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  let offM := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) +
    (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
  let anchor := texV2 (StandardClause.fracEven u) + ((1, -2) : Site)
  have hoffP : keptOffset w 0 = offP := rfl
  have hoffM : keptOffset w 2 = offM := by
    change ClosedPathAlt.shiftQ w + ClosedPathAlt.cofW w
      (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) = offM
    simp [offM, ClosedPathAlt.shiftQ, ClosedPathAlt.cofW, altOff, W1Odd,
      vP1, vP2, vQ1, vQ2, add_comm]
  obtain ⟨hP, hM⟩ := parent_horizontal_contacts u hw y hy hyv
  change y - offP ∈ placedSites (hStringAt (SiteStrings.hWordOf u true) 0) at hP
  rw [StdCornerAnchors.stdAnchorY_even] at hM
  change y + V - offM ∈ placedSites (hRevStringAt (SiteStrings.hWordOf u true).reverse anchor) at hM
  constructor
  · change y ∈ placedSites (hStringAt (SiteStrings.hWordOf u true) (keptOffset w 0))
    rw [hoffP, ← zero_add offP, ← GlueChain.hStringAt_shift, GlueRespectsAll.ps_map_shift]
    exact List.mem_map.2 ⟨_, hP, sub_add_cancel _ _⟩
  · change y + V ∈ placedSites
      (hRevStringAt (SiteStrings.hWordOf u true).reverse (anchor + keptOffset w 2))
    rw [hoffM, ← GlueChain.hRevStringAt_shift, GlueRespectsAll.ps_map_shift]
    exact List.mem_map.2 ⟨_, hM, sub_add_cancel _ _⟩

set_option maxHeartbeats 400000 in
/-- The second-vector law uses the selected forward and reverse horizontal values of the same glue. -/
theorem weak_even_v2_of_selected (f : Word → JSlice) (u u1 u2 : Word)
    (hg : JointInduction.GoodBelow JointFamilyPaper.paperJointData f (u ++ [Digit.three]).length)
    (hw : ¬ IsBase (u ++ [Digit.three]))
    (hreg : SurgicalWeak.regsAt (u ++ [Digit.three]) = (some u1, some u2))
    (o : PartialOdometer) (κ : ℕ → ℤ)
    (hdom : o.dom = altEvenTile PaperAltBase.paperAltBaseTiles (u ++ [Digit.three]))
    (hsel : SelectedValues (u ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ o.val) :
    LatticeSelfCompatible o (texV2 ((parentsAt (u ++ [Digit.three])).current .even))
      (offsetA ((parentsAt (u ++ [Digit.three])).current .even).num
        ((parentsAt (u ++ [Digit.three])).current .even).den true) := by
  let w := u ++ [Digit.three]
  let V := texV2 (curE w)
  let a := aP2 w
  let b := aQ2 w
  let C := AltGlueOdd.Cq w
  let offP := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus)
  let offM := altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) +
    (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hT2 : (stateAt w).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hq : (parentsAt w).even = StandardClause.fracEven u2 :=
    (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  obtain ⟨β, hdQ, hcQ, hhQ⟩ := AltSevenFamily.regEven_data JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w.length hg u2 hl2
  have hbot := AltLatticeOddWWrap.std_bottom_even JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w.length hg u2 hl2 β hcQ
  have hu2 : u2 = u := by
    have hr := congrArg Prod.snd hreg
    rw [LSidesEvenK.regsAt_snoc_three] at hr
    exact (Option.some.inj hr).symm
  have hoff0 : (ClosedPathAlt.altEvenD w).getD 0 0 = offP := by rfl
  have hoff3 : (ClosedPathAlt.altEvenD w).getD 3 0 = offM := by
    change ClosedPathAlt.shiftQ w + ClosedPathAlt.cofW w
      (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) = offM
    simp [offM, ClosedPathAlt.shiftQ, ClosedPathAlt.cofW, altOff, W1Odd, vP1, vP2, vQ1, vQ2, add_comm]
  have haff0 : (ClosedPathAlt.altEvenAff w).getD 0 0 = 0 := by
    change altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) = 0
    exact AltLatticeCorrE.aff0_zero u
  have hm : altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) = a := by
    cases h : W1Odd w <;>
      simp [altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, a, aP2, offsetA]
  have haff3 : (ClosedPathAlt.altEvenAff w).getD 3 0 = a + a := by
    change altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus) + aP2 w = a + a
    rw [hm]
  have hchildA : offsetA (curE w).num (curE w).den true = b + (a + a) := by
    dsimp [a, b, aP2, aQ2, curE, offsetA, Parents.current, Parents.combine]
    ext <;> simp <;> ring
  have hC : C = texV1Even (StandardClause.fracEven u2) +
      texV2 (StandardClause.fracEven u2) + ((1 : ℤ), (-1 : ℤ)) := by
    simp [C, AltGlueOdd.Cq, hq]
  change LatticeSelfCompatible o V (offsetA (curE w).num (curE w).den true)
  rw [hchildA]
  apply AltLatticeCore.latticeSelfCompatible_of_four o V (b + (a + a))
    (2 * (2 * (dotS b (V - offM) + dotS (a + a) V + κ 3 - κ 0) - dotS b C))
  intro y hy hyv
  have hy' : y ∈ altEvenTile AltRotStep.B w := by simpa [w, hdom] using hy
  have hyv' : y + V ∈ altEvenTile AltRotStep.B w := by simpa [w, hdom] using hyv
  have hgeom := parent_bottom_contacts u hw y hy' hyv'
  change y - offP ∈ (stateAt w).tEven ∧
    y - offP + texV2 (parentsAt w).even ∈ (stateAt w).tEven ∧
    C - (y + V - offM) ∈ (stateAt w).tEven ∧
    C - (y + V - offM) + texV2 (parentsAt w).even ∈ (stateAt w).tEven at hgeom
  obtain ⟨hz, hzv, hr, hrv⟩ := hgeom
  rw [hT2] at hz hzv hr hrv
  rw [hq] at hzv hrv
  have hβ0 : (f u2).tEven.val (y - offP) = β := hbot _ hz hzv
  have hβR : (f u2).tEven.val (C - (y + V - offM)) = β := hbot _ hr hrv
  have hJ := (AltLatticeCorrE.classify_V3 u hw y hy' hyv').2
  change y + V ∈ shift (stateAt w).tEven offM at hJ
  rw [mem_shift, hT2] at hJ
  have hhalf := (hhQ (y + V - offM) (by rw [hdQ]; exact hJ)).2
  rw [← hC, hβR] at hhalf
  have hhalf' : 2 * (β - (f u2).tEven.val (y + V - offM)) =
      dotS b C - 2 * dotS b (y + V - offM) := by
    simpa [b, aQ2, offsetA, hq] using hhalf
  obtain ⟨hqF, hqR⟩ := selected_overlap_endpoints u u2 hu2 hw y hy' hyv'
  have hv0 := hsel.1 y hqF
  rw [keptField_even _ _ _ _ 0 0 rfl (by decide) _ _ hoff0 haff0] at hv0
  have hv2 := hsel.2.2.1 (y + V) hqR
  rw [keptField_even _ _ _ _ 2 3 rfl (by decide) _ _ hoff3 haff3] at hv2
  simp only [GlueRespectsStd.pl, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
    hβ0] at hv0
  unfold AltLatticeCore.defect
  simp only [GlueRespectsStd.pl, dotS, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at hv2 hhalf' ⊢
  nlinarith only [hv0, hv2, hhalf']

end FLatticePaper.Tiles.WeakAltSelectedV2
