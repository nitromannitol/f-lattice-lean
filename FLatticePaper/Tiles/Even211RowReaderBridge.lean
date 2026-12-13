import FLatticePaper.Tiles.Even211RowConnectivity
import FLatticePaper.Tiles.Even211ArithmeticReader

/-! Transfer Boolean interval certificates to the actual aperture candidate. -/
namespace FLatticePaper.Tiles.Even211RowReaderBridge
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments AlternateEvenTwoOneOneCoverCondition Even211ArithmeticReader

/-- Execute the cell reader at precisely the cells of a closed row interval. -/
def segmentRead (s : Segment) : Bool :=
  (List.range (s.right - s.left + 1).toNat).all
    (fun n => cellRead (s.left + (n : ℤ), s.row))

theorem segmentRead_correct (s : Segment) (h : segmentRead s = true) :
    cells s ⊆ candidate := by
  rintro ⟨x,y⟩ hc
  obtain ⟨rfl,hl,hr⟩ := (mem_cells s x y).mp hc
  have hn : (x - s.left).toNat < (s.right - s.left + 1).toNat := by omega
  have hh := List.all_eq_true.mp h _ (List.mem_range.mpr hn)
  have heq : s.left + ((x - s.left).toNat : ℤ) = x := by omega
  apply (candidate_iff _).mpr
  simpa only [heq] using hh

/-- A point lies in the row union exactly when it lies in a listed segment. -/
theorem mem_rowUnion_iff (ss : List Segment) (c : GInt) :
    c ∈ rowUnion ss ↔ ∃ s ∈ ss, c ∈ cells s := by
  induction ss with
  | nil => simp [rowUnion]
  | cons s ss ih => simp [rowUnion, ih]

/-- An all-interval reader certificate gives the exact candidate inclusion. -/
theorem rowUnion_subset_of_read (ss : List Segment)
    (h : ss.all segmentRead = true) : rowUnion ss ⊆ candidate := by
  intro c hc
  obtain ⟨s,hs,hc⟩ := (mem_rowUnion_iff ss c).mp hc
  exact segmentRead_correct s (List.all_eq_true.mp h s hs) hc

end FLatticePaper.Tiles.Even211RowReaderBridge
