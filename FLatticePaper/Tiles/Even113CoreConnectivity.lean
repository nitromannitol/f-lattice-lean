import FLatticePaper.Tiles.Even113CoreReader
import FLatticePaper.Tiles.StandardAll
import FLatticePaper.Tiles.CellConnectivity

/-! Edge connectivity of the six actual standard-copy cell cores. -/
namespace FLatticePaper.Tiles.Even113CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause Even113PlacedMembership Even113ArithmeticReader Even113CoreReader

/-- Translation preserves edge connectivity. -/
theorem connected_shift (T : CellTile) (v : GInt) (h : EdgeConnected T) : EdgeConnected (shift T v) := by
  have htr : ∀ a b : GInt, CellAdj a b → CellAdj (a + v) (b + v) := by
    intro a b hab
    rcases hab with rfl | rfl | rfl | rfl
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inl (by abel)))
    · exact Or.inr (Or.inr (Or.inr (by abel)))
  have transport {a b : GInt}
      (hab : Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ CellAdj x y) a b) :
      Relation.ReflTransGen
        (fun x y => x ∈ shift T v ∧ y ∈ shift T v ∧ CellAdj x y) (a + v) (b + v) := by
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ⟨Finset.mem_image_of_mem _ hstep.1, Finset.mem_image_of_mem _ hstep.2.1,
        htr _ _ hstep.2.2⟩
  intro a ha b hb
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
  exact transport (h c hc d hd)

/-- Connected sets whose cells meet along an edge have connected union. -/
theorem connected_union_adjacent {S T : CellTile} (hS : EdgeConnectedIn S) (hT : EdgeConnectedIn T)
    {a b : GInt} (ha : a ∈ S) (hb : b ∈ T) (hab : CellAdj a b) : EdgeConnectedIn (S ∪ T) := by
  have hs : EdgeConnectedIn (insert b S) := by
    apply edgeConnectedIn_of_core hS (Finset.subset_insert b S)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨a,ha,hab⟩
    · exact Or.inl hx
  have hu := edgeConnectedIn_union hs hT (by simp) hb
  have he : insert b S ∪ T = S ∪ T := by
    ext x
    simp only [Finset.mem_union,Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inr hb
      · exact Or.inl hx
      · exact Or.inr hx
    · intro hx
      exact hx.elim (fun hx => Or.inl (Or.inr hx)) Or.inr
  simpa only [he] using hu

/-- Eight small core reads witness a connected spanning tree of the six placements. -/
theorem interface_reads :
    oddCell (0,0) = true ∧ oddCell (1,0) = true ∧
    evenCell (16,7) = true ∧ evenCell (-9,23) = true ∧
    evenCell (7,11) = true ∧ evenCell (0,0) = true ∧
    evenCell (-5,14) = true ∧ evenCell (8,3) = true := by
  decide +kernel

/-- The union of the six literal standard-copy cell cores is edge-connected. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) (17,7)
  let B := shift (cellTileOf oddParent) (-30,24)
  let C := shift (cellTileOf evenParent) 0
  let D := shift (cellTileOf evenParent) (-20,0)
  let E := shift (cellTileOf evenParent) (7,11)
  let F := shift (cellTileOf evenParent) (-13,11)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.one]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.one,Digit.one]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  obtain ⟨o0,o1,e16,en9,e7,e0,en5,e8⟩ := interface_reads
  have hCE : ((7,11) : GInt) ∈ C ∧ ((7,11) : GInt) ∈ E := by
    constructor <;> rw [mem_shift,evenCell_iff]
    · exact e7
    · exact e0
  have hCF : ((-5,14) : GInt) ∈ C ∧ ((-5,14) : GInt) ∈ F := by
    constructor <;> rw [mem_shift,evenCell_iff]
    · exact en5
    · exact e8
  have hDF : ((-13,11) : GInt) ∈ D ∧ ((-13,11) : GInt) ∈ F := by
    constructor <;> rw [mem_shift,evenCell_iff]
    · exact e7
    · exact e0
  have hAC : ((17,7) : GInt) ∈ A ∧ ((16,7) : GInt) ∈ C := by
    constructor
    · rw [mem_shift,oddCell_iff]; exact o0
    · rw [mem_shift,evenCell_iff]; exact e16
  have hBD : ((-29,24) : GInt) ∈ B ∧ ((-29,23) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,oddCell_iff]; exact o1
    · rw [mem_shift,evenCell_iff]; exact en9
  have hCEconn : EdgeConnectedIn (C ∪ E) := edgeConnectedIn_union hC hE hCE.1 hCE.2
  have hCEFconn : EdgeConnectedIn ((C ∪ E) ∪ F) :=
    edgeConnectedIn_union hCEconn hF (Finset.mem_union_left _ hCF.1) hCF.2
  have hCEFDconn : EdgeConnectedIn (((C ∪ E) ∪ F) ∪ D) :=
    edgeConnectedIn_union hCEFconn hD (Finset.mem_union_right _ hDF.2) hDF.1
  have hAadj : CellAdj ((16,7) : GInt) (17,7) := by left; rfl
  have hCEFDAconn : EdgeConnectedIn ((((C ∪ E) ∪ F) ∪ D) ∪ A) :=
    connected_union_adjacent hCEFDconn hA
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hAC.2))) hAC.1 hAadj
  have hBadj : CellAdj ((-29,23) : GInt) (-29,24) := by right; right; left; rfl
  have hAll : EdgeConnectedIn (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) :=
    connected_union_adjacent hCEFDAconn hB (Finset.mem_union_left _ (Finset.mem_union_right _ hBD.2)) hBD.1 hBadj
  have hEq : (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = core := by
    change (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)

end FLatticePaper.Tiles.Even113CoreConnectivity
