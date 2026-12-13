import FLatticePaper.Tiles.CorrectedLQFam
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.LDisjointBase
import FLatticePaper.Tiles.CommonExtensionWitness
import FLatticePaper.Tiles.TileHalfTurnL

/-! # The canonical points in the last even head

The positive last head carries either the half-turn of the origin of the even
tile, or the second even period less the second odd period. These sites are
obtained from the origins of the standard pieces of the base head. -/

namespace FLatticePaper.Tiles.CorrectedLQHeadVertices

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedLQFam SurgicalWeak

/-- The half-turn of a point in the printed alternate odd tile is a point of that tile. -/
theorem altOddT_reflect (w : Word) (z : Site) (hz : z ∈ altOddT w) :
    altD w true - z ∈ altOddT w := by
  have hc : altD w true = AltPieces.centreOdd (W1Odd w) (parentsAt w).odd (parentsAt w).even := by
    cases h : W1Odd w <;> apply Prod.ext <;>
      simp [altD, AltPieces.centreOdd, h, vP1, vP2, vQ1, vQ2, texV1Odd, texV1Even, texV2] <;> ring
  rw [hc]
  exact (AltPieces.altOdd_halfTurn w z).mp hz

private theorem register_origin (w : Word) :
    (0 : Site) ∈ (stateAt w).tOdd ∧ (0 : Site) ∈ (stateAt w).tEven := by
  have hr := WeakStepPaper.regsAt_tiles w
  constructor
  · cases h : (regsAt w).1 with
    | none => rw [hr.2.1 h]; decide
    | some v => rw [hr.1 v h]; exact CommonExtWitness.zero_mem_oddTile v
  · cases h : (regsAt w).2 with
    | none => rw [hr.2.2.2 h]; decide
    | some v => rw [hr.2.2.1 v h]; exact CommonExtWitness.zero_mem_evenTile v

private theorem zero_alt_base {w : Word} (hw : IsBase w) : (0 : Site) ∈ altOddT w := by
  rcases hw with rfl | hthree | htwo
  · decide
  · have he : w = List.replicate w.length Digit.three := List.eq_replicate_iff.mpr ⟨rfl,hthree⟩
    rw [he]
    generalize w.length = j
    cases j with
    | zero => decide
    | succ j =>
      rw [LDisjointBase.head_shape_threes (j+1) (by omega), mem_shift]
      change ((-1,-1) : Site) ∈ PaperAltBase.ladderAltF (2*((j+1 : ℕ) : ℤ)+2)
      simp [PaperAltBase.ladderAltF, PaperAltBase.boxF]
      omega
  · have he : w = List.replicate w.length Digit.two := List.eq_replicate_iff.mpr ⟨rfl,htwo⟩
    rw [he]
    change (0 : Site) ∈ altOddT (LBaseHeads.twos w.length)
    rw [LBaseHeads.mem_head]
    change AltRotBase.boxP (2*(w.length : ℤ)+3) 0 1 ∧
      AltRotBase.nearP (2*(w.length : ℤ)+3) 0 1
    omega

private theorem zero_alt (w : Word) : (0 : Site) ∈ altOddT w := by
  by_cases hw : IsBase w
  · exact zero_alt_base hw
  obtain ⟨s,_,ht⟩ := AltPieces.altOddTile_eq PaperAltBase.paperAltBaseTiles hw
  have hp := register_origin w
  rw [altOddT, ht]
  apply Finset.mem_union_left
  rw [AltPieces.mem_oddStd_iff]
  cases h : W1Odd w
  · right
    refine ⟨0, ?_, by simpa only [AltRotStep.shift_zero] using hp.2⟩
    have hp : (phase w == 1) = false := h
    simp [AltPieces.oddQOffs, AltRotStep.offP0, SurgicalAlt.altP0Coeff, SurgicalAlt.coeffOff, hp, Prod.zero_eq_mk]
  · left
    refine ⟨0, ?_, by simpa only [AltRotStep.shift_zero] using hp.1⟩
    have hp : (phase w == 1) = true := h
    simp [AltPieces.oddPOffs, AltRotStep.offP0, SurgicalAlt.altP0Coeff, SurgicalAlt.coeffOff, hp, Prod.zero_eq_mk]

private theorem shifted_zero (w : Word) (hw : W1Odd w = true) : vP2 w-vQ1 w ∈ altOddT w := by
  have hn := ConnectedAltL.not_base_of_W1Odd w hw
  obtain ⟨s,_,ht⟩ := AltPieces.altOddTile_eq PaperAltBase.paperAltBaseTiles hn
  rw [altOddT, ht]
  apply Finset.mem_union_left
  rw [AltPieces.mem_oddStd_iff]
  left
  refine ⟨vP2 w-vQ1 w, ?_, ?_⟩
  · have hp : (phase w == 1) = true := hw
    simp [AltPieces.oddPOffs, AltRotStep.offP0, AltRotStep.shP, SurgicalAlt.altP0Coeff,
      SurgicalAlt.coeffOff, SurgicalDict.altShifts, hp, vP2, vQ1, sub_eq_add_neg, add_comm]
  · rw [mem_shift, sub_self]
    exact (register_origin w).1

private theorem count_word (v : Word) (s : Digit) (hs : s ≠ Digit.three) (k : ℕ) :
    trailingCount Digit.three (v ++ [s] ++ List.replicate k Digit.three) = k := by
  induction k with
  | zero => simp [JointRot.trailingCount_snoc, hs]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, JointRot.trailingCount_snoc, ih]
    simp

/-- The canonical site of the positive last head in the frame of the even tile. -/
theorem last_head_vertex (v : Word) (s : Digit) (k : ℕ) (hs : s ≠ Digit.three) :
    let u := v ++ [s] ++ List.replicate k Digit.three
    let U := texV1Even (SiteInduction.curE u)
    let V := texV2 (SiteInduction.curE u)
    let B := vP2 u
    (if W1Odd u then U+V+(1,-1) else V-B) ∈ lastHeadCells u true := by
  let u := v ++ [s] ++ List.replicate k Digit.three
  let z := if s = Digit.one then
      if W1Odd u then altD v true else vP2 v-vQ1 v
    else if W1Odd u then altD v true-(vP2 v-vQ1 v) else 0
  have hpre : stripTrailing Digit.three u = v ++ [s] := JointRot.strip_of_defined _ _ hs v k
  have hcnt : trailingCount Digit.three u = k := count_word v s hs k
  have hphase : W1Odd u = W1Odd (v ++ [s]) := JointRot.W1Odd_append_replicate _ _ _ (by decide)
  have hlast : (v ++ [s]).getLast? = some s := by simp
  have hreg : (regsAt (v ++ [s])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    cases s <;> first | rfl | exact (hs rfl).elim
  have hparents : parentsAt u =
      ⟨(parentsAt (v ++ [s])).odd,
        ⟨(parentsAt (v ++ [s])).even.num + 2 * k * (parentsAt (v ++ [s])).odd.num,
          (parentsAt (v ++ [s])).even.den + 2 * k * (parentsAt (v ++ [s])).odd.den⟩⟩ :=
    JointRot.parents_append_threes (v ++ [s]) k
  have hz : z ∈ altOddT v := by
    cases s with
    | one =>
      cases h : W1Odd v
      · simpa [z,hphase,ConnectedAltL.W1Odd_snoc_one,h] using altOddT_reflect v 0 (zero_alt v)
      · simpa [z,hphase,ConnectedAltL.W1Odd_snoc_one,h] using shifted_zero v h
    | two =>
      cases h : W1Odd v
      · simpa [z,hphase,ConnectedAltL.W1Odd_snoc_two,h] using zero_alt v
      · simpa [z,hphase,ConnectedAltL.W1Odd_snoc_two,h] using altOddT_reflect v _ (shifted_zero v h)
    | three => exact (hs rfl).elim
  let y := if W1Odd u then
      texV1Even (SiteInduction.curE u)+texV2 (SiteInduction.curE u)+(1,-1)
    else texV2 (SiteInduction.curE u)-vP2 u
  have he : y - FLatticePaper.Tiles.ConnectedAltL.eHeadPos u true (lastIdx u) = z := by
    unfold y z FLatticePaper.Tiles.ConnectedAltL.eHeadPos lastIdx
    simp only [evenLInitOff, if_true, q0Off]
    rw [hcnt,hphase,hpre,hlast]
    cases s with
    | one =>
      rw [ConnectedAltL.W1Odd_snoc_one]
      cases h : W1Odd v <;> apply Prod.ext <;>
        simp [h,hparents,altD,evenKCoeff,SurgicalDict.offsetQ0,altOff,SurgicalAlt.coeffOff,
          vP1,vP2,vQ1,vQ2,SiteInduction.curE,parentsAt_append_singleton,
          Parents.step,Parents.current,Parents.combine,texV1Odd,texV1Even,texV2] <;> ring
    | two =>
      rw [ConnectedAltL.W1Odd_snoc_two]
      cases h : W1Odd v <;> apply Prod.ext <;>
        simp [h,hparents,altD,evenKCoeff,SurgicalDict.offsetQ0,altOff,SurgicalAlt.coeffOff,
          vP1,vP2,vQ1,vQ2,SiteInduction.curE,parentsAt_append_singleton,
          Parents.step,Parents.current,Parents.combine,texV1Odd,texV1Even,texV2] <;> ring
    | three => exact (hs rfl).elim
  change y ∈ lastHeadCells u true
  rw [lastHeadCells, JointRot.mem_placed]
  change y-FLatticePaper.Tiles.ConnectedAltL.eHeadPos u true (lastIdx u) ∈
    (regOdo cellData (fun v => domOdo (altOddT v)) (fun v => domOdo (altEvenT v))
      (regsAt (stripTrailing Digit.three u)).1 true).dom
  rw [he,hpre,hreg]
  exact hz

end FLatticePaper.Tiles.CorrectedLQHeadVertices
