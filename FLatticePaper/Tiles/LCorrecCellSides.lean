import FLatticePaper.Tiles.CorrectedDomainsFamily

/-! # Boundary sides of the L-corrections -/

namespace FLatticePaper.Tiles.LCorrecCellSides

open FLatticePaper.Farey
open JointFamily LCorrecProps
open JointInduction (GoodBelow)
open JointRot (below_of_lt)

/-- The domain and side agreement of the joint odometers give the boundary sides of the printed L-corrections. -/
theorem lCellSides_of_family (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (hf : IsJointFamily D f) : LCellSides := by
  constructor
  · intro w hw plus elong s hs x hx
    let u := w ++ [Digit.one]
    have hlt : w.length < u.length := by simp [u]
    have hg : GoodBelow D f u.length := fun v _ => hf v
    have hdom := CorrectedDomainsFamily.oddL_dom D hS hB f u hg w hlt hw plus elong
    rw [below_of_lt f u w hlt] at hdom
    obtain ⟨_, _, hT, hL⟩ := (hf w).1
    obtain ⟨_, _, _, _, _, _, _, _, ht, _, _, _⟩ := hT
    rw [hS] at ht
    change (f w).tOdd.dom = Standard.oddTile w at ht
    obtain ⟨_, h⟩ := (hL.1 plus elong hw).2.2
    rw [hlS] at h
    obtain ⟨hLx, hTx, _⟩ := h s hs x hx
    exact ⟨hdom ▸ hLx, ht ▸ hTx⟩
  · intro w hw plus elong s hs x hx
    let u := w ++ [Digit.one]
    have hlt : w.length < u.length := by simp [u]
    have hg : GoodBelow D f u.length := fun v _ => hf v
    have hdom := CorrectedDomainsFamily.evenL_dom D hS hB f u hg w hlt hw plus elong
    rw [below_of_lt f u w hlt] at hdom
    obtain ⟨_, _, hT, hL⟩ := (hf w).1
    obtain ⟨_, _, _, _, _, _, _, _, _, ht, _, _⟩ := hT
    rw [hS] at ht
    change (f w).tEven.dom = Standard.evenTile w at ht
    obtain ⟨_, h⟩ := (hL.2 plus elong hw).2.2
    rw [hlS] at h
    obtain ⟨hLx, hTx, _⟩ := h s hs x hx
    exact ⟨hdom ▸ hLx, ht ▸ hTx⟩

/-- The elongated even L-corrections contain the two sides in item (2) of the L-correction lemma. -/
theorem lCorrecSides_of_family (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (hf : IsJointFamily D f) : LCorrecSides :=
  fun w hw plus s hs => (lCellSides_of_family D hS hB hlS f hf).2 w hw plus true s
    hs

end FLatticePaper.Tiles.LCorrecCellSides
