import FLatticePaper.Tiles.ThreeOneEvenGrade
import FLatticePaper.Tiles.ThreeOneOddOrderedDispatch

/-! The two outer vertical pairs of the ordinary first even three-run exit. -/
namespace FLatticePaper.Tiles.SolThreeOneEvenOuterVertical

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause StandardBoundary ChildGlue ThreeOneHorizontal BoundaryWalks
open ThreeOneOddOrderedDispatch (reverseEdges)

private abbrev p (k i : ℕ) : GInt := (evenP (exitWord k)).getD i 0
private abbrev q (k j : ℕ) : GInt := (evenQ (exitWord k)).getD j 0

def oddCells (k i : ℕ) : CellTile := shift (cellTileOf (oddTile (run k))) (p k i)
def evenCells (k j : ℕ) : CellTile := shift (cellTileOf (evenTile (run k))) (q k j)

theorem first_placements (k : ℕ) :
    p k 0 = (oddP (exitWord k)).getD 0 0 ∧ q k 0 = (oddQ (exitWord k)).getD 0 0 := by
  simp only [p, q, ThreeOneEvenGrade.first_exit_p_offsets, ThreeOneEvenGrade.first_exit_q_offsets,
    (ThreeOneVerticalPhysicalJ0.actual_offsets k).1, (ThreeOneVerticalPhysicalJ0.actual_offsets k).2]
  exact ⟨rfl, rfl⟩

theorem first_interface (k : ℕ) :
    let block := ThreeOneOddOrderedDispatch.oddBlock k 0 0
    block.Sublist (edgesFrom (p k 0 + F2Word.sum (oddBottom (run k)))
      (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)) ∧
    (reverseEdges block).Sublist (edgesFrom (q k 0 + F2Word.sum (evenRight (run k)))
      ((evenRight (run k)).map Unit4.neg)) ∧
    (∀ e, e ∈ block ↔
      e ∈ (oddCells k 0).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k 0).boundaryEdges) := by
  have h := ThreeOneOddOrderedDispatch.ordered_mixed_interface k 0 0
  unfold oddCells evenCells
  rw [(first_placements k).1, (first_placements k).2]
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- Common shift from the odd-child P[1]/Q[3] placements to even-child P[3]/Q[1]. -/
def mateShift (k : ℕ) : GInt := (-2 * denominator k, denominator k)

theorem mate_placements (k : ℕ) :
    p k 3 = (oddP (exitWord k)).getD 1 0 + mateShift k ∧
    q k 1 = (oddQ (exitWord k)).getD 3 0 + mateShift k := by
  have h := ThreeOneVerticalReflectedJ0.reflected_placements k
  simp only [p, q, ThreeOneEvenGrade.first_exit_p_offsets, ThreeOneEvenGrade.first_exit_q_offsets]
  change (2 - denominator k, 2 * denominator k + 4) = _ ∧
    (2 - 2 * denominator k, 2 * denominator k + 2) = _
  simp only [h.1, h.2.1, mateShift, Prod.mk_add_mk, Prod.mk.injEq]
  omega

def mateBlock (k : ℕ) : List (GInt × GInt) :=
  (ThreeOneOddOrderedDispatch.oddBlock k 1 3).map (transE (mateShift k))

theorem mate_interface (k : ℕ) :
    (mateBlock k).Sublist (edgesFrom (p k 3 + F2Word.sum (oddRight (run k)))
      ((oddRight (run k)).map Unit4.neg ++ oddBottom (run k))) ∧
    (reverseEdges (mateBlock k)).Sublist (edgesFrom (q k 1 + F2Word.sum (evenBottom (run k)))
      (evenRight (run k))) ∧
    (∀ e, e ∈ mateBlock k ↔
      e ∈ (oddCells k 3).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k 1).boundaryEdges) := by
  let t := mateShift k
  have hp : (oddP (exitWord k)).getD 1 0 + F2Word.sum (oddRight (run k)) + t =
      p k 3 + F2Word.sum (oddRight (run k)) := by rw [(mate_placements k).1]; abel
  have hq : (oddQ (exitWord k)).getD 3 0 + F2Word.sum (evenBottom (run k)) + t =
      q k 1 + F2Word.sum (evenBottom (run k)) := by rw [(mate_placements k).2]; abel
  have h := ThreeOneOddOrderedDispatch.ordered_mixed_interface k 1 3
  have hodd : (ThreeOneOddOrderedDispatch.oddBlock k 1 3).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 1 0 + F2Word.sum (oddRight (run k)))
        ((oddRight (run k)).map Unit4.neg ++ oddBottom (run k))) := h.1
  have heven : (ThreeOneOddOrderedDispatch.evenBlock k 1 3).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 3 0 + F2Word.sum (evenBottom (run k)))
        (evenRight (run k))) := h.2.1
  refine ⟨?_, ?_, ?_⟩
  · have hs := hodd.map (transE t)
    rw [← edgesFrom_translate, hp] at hs
    exact hs
  · have hs := heven.map (transE t)
    rw [← edgesFrom_translate, hq] at hs
    simpa only [mateBlock, t, ThreeOneOddOrderedDispatch.evenBlock, reverseEdges,
      ← List.map_reverse, List.map_map, Function.comp_def, transE, edgeRev] using hs
  · intro e
    have hmap : e ∈ mateBlock k ↔ transE (-t) e ∈ ThreeOneOddOrderedDispatch.oddBlock k 1 3 := by
      change e ∈ (ThreeOneOddOrderedDispatch.oddBlock k 1 3).map (transE t) ↔ _
      constructor
      · intro he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        have ht := transE_transE_neg (-t) a
        rw [neg_neg] at ht
        simpa only [ht] using ha
      · intro he
        exact List.mem_map.mpr ⟨transE (-t) e, he, transE_transE_neg t e⟩
    have htOdd : oddCells k 3 = shift (ThreeOneOddOrderedDispatch.oddCells k 1) t := by
      simp only [oddCells, ThreeOneOddOrderedDispatch.oddCells, Standard.shift_shift,
        (mate_placements k).1, t]
      rfl
    have htEven : evenCells k 1 = shift (ThreeOneOddOrderedDispatch.evenCells k 3) t := by
      simp only [evenCells, ThreeOneOddOrderedDispatch.evenCells, Standard.shift_shift,
        (mate_placements k).2, t]
      rfl
    rw [hmap, ThreeOneOddOrderedDispatch.odd_physical_iff, htOdd, htEven,
      AltItem5.mem_boundaryEdges_shift, AltItem5.mem_boundaryEdges_shift]
    simp only [transE, sub_eq_add_neg]

end FLatticePaper.Tiles.SolThreeOneEvenOuterVertical
