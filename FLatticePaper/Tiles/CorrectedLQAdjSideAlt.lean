import FLatticePaper.Tiles.CorrectedLQLastHeadSub
import FLatticePaper.Tiles.CorrectedLQOverlapSide
import FLatticePaper.Tiles.CorrectedLQShortFeet
import FLatticePaper.Tiles.CorrectedLQShortHeads
import FLatticePaper.Tiles.CorrectedLQHeadContact

/-! # The adjacent alternate even copy at a two-prefix

The short correction lies in the standard tile. Elongation adds one head, which meets
both the standard tile and its adjacent alternate translate. -/

namespace FLatticePaper.Tiles.CorrectedLQAdjSideAlt

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands CorrectedLQ CorrectedLQFam
open CorrectedLQLastHeadSub

/-- A site of the long correction outside the short correction lies in its last head. -/
theorem long_last_or_short (u : Word) (plus : Bool) {y : Site}
    (hy : y ∈ evenLCells u plus true) (hs : y ∉ evenLCells u plus false) :
    y ∈ lastHeadCells u plus := by
  unfold evenLCells at hy hs
  simp only [JointRot.evenLPieces_split, Bool.false_eq_true, if_false, if_true, Nat.sub_zero] at hy hs
  obtain ⟨p,hp,hy⟩ := JointGlue.mem_pieceUnion.mp hy
  rcases List.mem_append.mp hp with hf | hh
  · exact (hs (JointGlue.mem_pieceUnion.mpr ⟨p, List.mem_append_left _ hf, hy⟩)).elim
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
  have hlt := List.mem_range.mp hi
  have hlast : i = lastIdx u := by
    by_contra he
    apply hs
    have h : i < 2 * (trailingCount Digit.three u+1)-1 := by unfold lastIdx at he; omega
    exact JointGlue.mem_pieceUnion.mpr
      ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩), hy⟩
  subst i
  exact hy

/-- Both short corrections of a two-prefix word are contained in the standard even tile. -/
theorem short_subset (m k : ℕ) (plus : Bool) :
    evenLCells (word m k) plus false ⊆ evenTile (word m k) := by
  intro y hy
  unfold evenLCells at hy
  rw [JointRot.evenLPieces_split] at hy
  obtain ⟨p,hp,hp'⟩ := JointGlue.mem_pieceUnion.mp hy
  rcases List.mem_append.mp hp with hf | hh
  · exact CorrectedLQShortFeet.evenFoot_subset m k plus (JointGlue.mem_pieceUnion.mpr ⟨p,hf,hp'⟩)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    have hi' := List.mem_range.mp hi
    have hk := CorrectedLQShortHeads.count_word m k
    change trailingCount Digit.three (word m k) = k at hk
    rw [hk] at hi'
    exact CorrectedLQShortHeads.head_cells_subset m k i (by simp at hi'; omega) plus hp'

/-- The short correction at a two-prefix meets the adjacent standard copy on the kept side. -/
theorem adj_side_std_eq (u : Word) (hu : EvenLDefined u)
    (hbase : ∀ d ∈ stripTrailing Digit.three u, d = Digit.two) (plus : Bool) (y : Site)
    (hy : y ∈ evenLCells u plus false) (ha : y - adjStd u plus ∈ evenTile u) :
    y ∈ placedSites (sideString (SiteStrings.hWordOf u true) (SiteStrings.vWordOf u true) 0 (vSide (W1Odd u) plus)) := by
  obtain ⟨m,k,rfl⟩ := word_of u hu hbase
  exact CorrectedLQOverlapSide.adj_std_side_of_mem_evenTile _ _ _ (short_subset m k plus hy) ha

/-- The pure-two adjacent alternate overlap lies on the kept side inside the tile and in the last head outside. -/
theorem adj_side_alt_fam : AdjSideAltFam := by
  intro u hu _ hbase plus
  obtain ⟨m,k,rfl⟩ := word_of u hu hbase
  refine ⟨?_, CorrectedLQHeadContact.last_head_contact (word m k) hu plus⟩
  intro y hy ha
  refine ⟨fun he => CorrectedLQOverlapSide.adj_side_of_mem_evenTile _ _ _ he ha, ?_⟩
  intro he
  exact long_last_or_short _ _ hy (fun hs => he (short_subset m k plus hs))

end FLatticePaper.Tiles.CorrectedLQAdjSideAlt
