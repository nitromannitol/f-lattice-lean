import FLatticePaper.Tiles.CorrectedLQOppFamK0Charts
import FLatticePaper.Tiles.CorrectedLQOppFamK0Glue
import FLatticePaper.Tiles.HeadQPieces

/-! # The short plus correction against the opposite base tile

In the L-correction's frame, the stem and first head are compared with the
near-ladder copy at their common unexceptional site.  The bridge is disjoint
from that copy.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppFamK0Local

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.EvenPlusBase FLatticePaper.Tiles.CorrectedLQOppFamK0
open FLatticePaper.Tiles.CorrectedLQOppFamK0Charts FLatticePaper.Tiles.CorrectedLQOppFamK0Glue

/-- The opposite copy in the frame of the short plus L-correction. -/
def oppositePiece (m : ℕ) (E : PartialOdometer) : Piece :=
  stdPiece E (2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) ((m : ℤ) + 1, -(m : ℤ) - 2)

/-- The opposite copy's placed domain in paper coordinates. -/
theorem opposite_placed (m : ℕ) (E : PartialOdometer)
    (hE : E.dom = nladderN (2 * (m : ℤ) + 4)) (x : Site) :
    x ∈ (oppositePiece m E).placed ↔
      (x.1 - (2 * (m : ℤ) + 3), x.2 - 2 * (2 * (m : ℤ) + 3) + 2) ∈ nladderF (2 * (m : ℤ) + 4) := by
  rw [placed_iff]
  change x - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) ∈ E.dom ↔ _
  rw [hE, HeadQPieces.hq_mem_nladderN]
  have e : x - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) + (0, 1) =
      (x.1 - (2 * (m : ℤ) + 3), x.2 - 2 * (2 * (m : ℤ) + 3) + 2) := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_sub]; ring
  rw [e]

/-- The opposite copy's placed value in paper coordinates. -/
theorem opposite_value (m : ℕ) (E : PartialOdometer)
    (hE : ∀ x ∈ E.dom, E.val x = paperNearLadderValue (2 * (m : ℤ) + 4) (x + (0, 1)))
    (x : Site) (hx : x ∈ (oppositePiece m E).placed) :
    pieceVal (oppositePiece m E) x =
      paperNearLadderValue (2 * (m : ℤ) + 4)
        (x.1 - (2 * (m : ℤ) + 3), x.2 - 2 * (2 * (m : ℤ) + 3) + 2) +
        ((m : ℤ) + 1) * x.1 + (-(m : ℤ) - 2) * x.2 := by
  have hm := (placed_iff _ x).mp hx
  change x - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) ∈ E.dom at hm
  have hv := hE _ hm
  have e : x - ((2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1) : Site) + (0, 1) =
      (x.1 - (2 * (m : ℤ) + 3), x.2 - 2 * (2 * (m : ℤ) + 3) + 2) := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_sub]; ring
  rw [e] at hv
  simp only [pieceVal, oppositePiece, stdPiece, hv, dotS]
  ring

/-- A short plus correction respects the opposite copy up to one constant in
the L frame. -/
theorem short_plus_local (m : ℕ) (pOdd pEven aOdd aEven : Word → PartialOdometer) (L E : PartialOdometer)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate m Digit.two) (pOdd (List.replicate m Digit.two))
      (pEven (List.replicate m Digit.two)))
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate m Digit.two) (aOdd (List.replicate m Digit.two))
      (aEven (List.replicate m Digit.two)))
    (hEd : E.dom = nladderN (2 * (m : ℤ) + 4))
    (hEv : ∀ x ∈ E.dom, E.val x = paperNearLadderValue (2 * (m : ℤ) + 4) (x + (0, 1)))
    (hR : RespectsPieces L [PP0 pOdd m, PP1 WeakStepPaper.paperS, PP2, PP3 pOdd aOdd m]) :
    ∃ c : ℤ, ∀ x ∈ L.dom, x ∈ (oppositePiece m E).placed →
      L.val x - pieceVal (oppositePiece m E) x = c := by
  let z : Site := (2 * (m : ℤ) + 3, 2 * (2 * (m : ℤ) + 3) - 1)
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hcover : PiecesCovered [PP0 pOdd m, PP1 WeakStepPaper.paperS, PP2, PP3 pOdd aOdd m] := by
    have h := evenLPieces_covered WeakStepPaper.paperS pOdd pEven aOdd aEven
      (List.replicate (m + 1) Digit.two) true false
    rw [evenPieces_base_plus_short] at h
    simpa only [PP0, PP1, PP2, PP3] using h
  have hshared := shared_site (2 * (m : ℤ) + 3) (by omega)
  have hz1 : z.1 = 2 * (m : ℤ) + 3 := rfl
  have hz2 : z.2 = 2 * (2 * (m : ℤ) + 3) - 1 := rfl
  have hzhead : z.2 - 1 = 2 * (2 * (m : ℤ) + 3) - 2 := by rw [hz2]; ring
  have hzqheight : z.2 - 2 * (2 * (m : ℤ) + 3) + 2 = 1 := by rw [hz2]; ring
  have hzs : z ∈ (PP0 pOdd m).placed := by
    change z ∈ (stdPiece (pOdd (List.replicate m Digit.two)) (1, 1) (0, 0)).placed
    rw [P0_placed pOdd pEven m hO]
    rw [hz1, hz2]
    exact hshared.1
  have hzh : z ∈ (PP3 pOdd aOdd m).placed := by
    rw [PP3_placed pOdd aOdd aEven m hA]
    rw [hz1, hzhead]
    exact hshared.2.1
  have hzhe : z ∉ (PP3 pOdd aOdd m).exc := by
    rw [PP3_exc_iff pOdd pEven aOdd m hO]
    intro h
    apply hshared.2.2.2
    rw [hz1, hzhead] at h
    exact h.1
  have hzq : z ∈ (oppositePiece m E).placed := by
    rw [opposite_placed m E hEd]
    have h := hshared.2.2.1
    have hd : 2 * (m : ℤ) + 3 + 1 = 2 * (m : ℤ) + 4 := by ring
    rw [hd] at h
    rw [hz1, sub_self, hzqheight]
    exact h
  have hzqv := opposite_value m E hEv z hzq
  have hzsval := P0_val pOdd pEven m hO z hzs
  have hzhval := PP3_val pOdd aOdd aEven m hA z hzh
  rw [hz1, hz2] at hzsval
  rw [hz1, hzhead, hz2] at hzhval
  rw [hz1, sub_self, hzqheight, hz2] at hzqv
  obtain ⟨c, hc⟩ := compare_of_respects L _ (oppositePiece m E) hR hcover z (by
    intro p hp x hxp _ hxq _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hq := (opposite_placed m E hEd x).mp hxq
    have hqv := opposite_value m E hEv x hxq
    have hd : 2 * (m : ℤ) + 3 + 1 = 2 * (m : ℤ) + 4 := by ring
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨hzs, by simp [PP0, stdPiece], ?_⟩
      have hs : (x.1 - 1, x.2) ∈ nstairF (2 * (m : ℤ) + 3) :=
        (P0_placed pOdd pEven m hO x).mp hxp
      have hv := P0_val pOdd pEven m hO x hxp
      have hq' := hq
      rw [← hd] at hq'
      have h := stem_comparison_of_mem (m : ℤ) x.1 x.2 hm hs hq'
      dsimp only at h
      rw [hd] at h
      unfold PP0
      rw [hv, hqv, hzsval, hzqv]
      linear_combination h
    · have hb := (P1_placed x).mp hxp
      have hy : x.2 ≤ 2 := by rcases hb with rfl | rfl | rfl | rfl <;> norm_num
      have hq' := hq
      rw [← hd] at hq'
      exact (bridge_disjoint (2 * (m : ℤ) + 3) x.1 x.2 (by omega) hy hq').elim
    · have hb := mem_E_of x hxp
      have hy : x.2 ≤ 2 := by omega
      have hq' := hq
      rw [← hd] at hq'
      exact (bridge_disjoint (2 * (m : ℤ) + 3) x.1 x.2 (by omega) hy hq').elim
    · refine ⟨hzh, hzhe, ?_⟩
      have hh := (PP3_placed pOdd aOdd aEven m hA x).mp hxp
      have hv := PP3_val pOdd aOdd aEven m hA x hxp
      have hq' := hq
      rw [← hd] at hq'
      have h := head_comparison_of_mem (m : ℤ) x.1 x.2 hm hh hq'
      dsimp only at h
      rw [hd] at h
      rw [hv, hqv, hzhval, hzqv]
      linear_combination h)
  exact ⟨c, fun x hx hq => hc x hx hq (by simp [oppositePiece, stdPiece])⟩

end FLatticePaper.Tiles.CorrectedLQOppFamK0Local
