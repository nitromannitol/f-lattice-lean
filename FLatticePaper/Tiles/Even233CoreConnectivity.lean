import FLatticePaper.Tiles.Even233TightCoverage
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! Connected standard-parent cell core for the actual even [two,two,three] piece. -/
namespace FLatticePaper.Tiles.Even233CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection
open Even113CoreConnectivity Even113CoreAttachment


/-- The actual ordinary parents and their registers. -/
def oddParent : Tile := (stateAt [Digit.two,Digit.three,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.two,Digit.three,Digit.three]).tEven

theorem parent_registers : (parentsAt [Digit.two,Digit.three,Digit.three]).odd = ⟨1,2⟩ ∧
    (parentsAt [Digit.two,Digit.three,Digit.three]).even = ⟨5,9⟩ ∧
    phase [Digit.two,Digit.three,Digit.three] = 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem parent_words : oddParent = oddTile [] ∧ evenParent = evenTile [Digit.two,Digit.three] := by
  constructor
  · change (stateAt (((([] : Word) ++ [Digit.two]) ++ [Digit.three]) ++ [Digit.three])).tOdd = oddTile []
    rw [tOdd_snoc_three,tOdd_snoc_three,tOdd_snoc_two]
  · change (stateAt ([Digit.two,Digit.three] ++ [Digit.three])).tEven = evenTile [Digit.two,Digit.three]
    rw [tEven_snoc_three]

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨1,2⟩ : Fraction) z := by
  rw [parent_words.1]
  exact SubOddCopy.mem_oddTile_iff [] z

/-- The actual even fraction follows directly from the parent recurrence. -/
theorem even_word_fraction : SiteInduction.curE [Digit.two,Digit.three] = (⟨5,9⟩ : Fraction) := rfl

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨5,9⟩ : Fraction) z := by
  rw [parent_words.2]
  simpa only [even_word_fraction] using SubEvenCopy.mem_evenTile_iff [Digit.two,Digit.three] z

/-- The actual alternate doubling shifts, computed from the registers and phase. -/
theorem doubling_shifts :
    SurgicalDict.altShifts (phase [Digit.two,Digit.three,Digit.three] == 1)
      (texV2 (parentsAt [Digit.two,Digit.three,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.two,Digit.three,Digit.three]).even) =
        ((8,8),(-10,-2)) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The exact plain odd and doubled even parent placements. -/
theorem parent_families :
    SurgicalAltTiles.altEvenPFam [Digit.two,Digit.three,Digit.three] =
      [shift oddParent (9,5), shift oddParent (-14,12)] ∧
    SurgicalAltTiles.altEvenQFam [Digit.two,Digit.three,Digit.three] =
      [shift (SurgicalDict.doubled evenParent (-10,-2)) 0,
       shift (SurgicalDict.doubled evenParent (-10,-2)) (3,5)] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Exact membership of the required sites in the six actual placed parents. -/
theorem required_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.two,Digit.three,Digit.three] ↔
    z - (9,5) ∈ oddParent ∨ z - (-14,12) ∈ oddParent ∨
    z ∈ evenParent ∨ z - (-10,-2) ∈ evenParent ∨
    z - (3,5) ∈ evenParent ∨ z - (-7,3) ∈ evenParent := by
  change z ∈ tileUnion (SurgicalAltTiles.altEvenPFam [Digit.two,Digit.three,Digit.three] ++
    SurgicalAltTiles.altEvenQFam [Digit.two,Digit.three,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h : z - (3,5) - (-10,-2) = z - (-7,3) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,SurgicalDict.doubled,sub_zero,h,or_assoc]

def required : Finset GInt := evenBoundaryPiece [Digit.two,Digit.three,Digit.three]
def tight : CellTile := cellTileOf required

def core : CellTile :=
    shift (cellTileOf oddParent) (9,5) ∪ shift (cellTileOf oddParent) (-14,12) ∪
    shift (cellTileOf evenParent) 0 ∪ shift (cellTileOf evenParent) (-10,-2) ∪
    shift (cellTileOf evenParent) (3,5) ∪ shift (cellTileOf evenParent) (-7,3)

/-- Four compact parent reads for one cell. -/
def oddCell (c : GInt) : Bool := decide
  (InH (⟨1,2⟩ : Fraction) c ∧ InH (⟨1,2⟩ : Fraction) (c + gOne) ∧
   InH (⟨1,2⟩ : Fraction) (c + gI) ∧ InH (⟨1,2⟩ : Fraction) (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (InH (⟨5,9⟩ : Fraction) c ∧ InH (⟨5,9⟩ : Fraction) (c + gOne) ∧
   InH (⟨5,9⟩ : Fraction) (c + gI) ∧ InH (⟨5,9⟩ : Fraction) (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_parent_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_parent_iff]

/-- Each of the six actual placed cores lies in the tight reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent (9,5) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (mem_shift.mp hz))
  have hB : shift oddParent (-14,12) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (by simpa using (mem_shift.mp hz)))))
  have hD : shift evenParent (-10,-2) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (3,5) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (-7,3) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- A literal contact cell witnesses that the actual core is nonempty. -/
theorem core_nonempty : core.Nonempty := by
  have ha : ((9,5) : GInt) ∈ shift (cellTileOf oddParent) (9,5) := by
    rw [mem_shift,oddCell_iff]
    decide +kernel
  refine ⟨(9,5), ?_⟩
  simp only [core,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))

/-- Five literal neighboring-cell pairs connect all six parent cores. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) (9,5)
  let B := shift (cellTileOf oddParent) (-14,12)
  let C := shift (cellTileOf evenParent) 0
  let D := shift (cellTileOf evenParent) (-10,-2)
  let E := shift (cellTileOf evenParent) (3,5)
  let F := shift (cellTileOf evenParent) (-7,3)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all []).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.two,Digit.three]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hCE : ((3,4) : GInt) ∈ C ∧ ((3,5) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((-1,5) : GInt) ∈ C ∧ ((-1,6) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((-7,3) : GInt) ∈ F ∧ ((-8,3) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCA : ((8,5) : GInt) ∈ C ∧ ((9,5) : GInt) ∈ A := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hDB : ((-13,11) : GInt) ∈ D ∧ ((-13,12) : GInt) ∈ B := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hCEconn : EdgeConnectedIn (C ∪ E) :=
    connected_union_adjacent hC hE hCE.1 hCE.2 (Or.inr (Or.inr (Or.inl rfl)))
  have hCEFconn : EdgeConnectedIn ((C ∪ E) ∪ F) :=
    connected_union_adjacent hCEconn hF (Finset.mem_union_left _ hCF.1) hCF.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hCEFDconn : EdgeConnectedIn (((C ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hCEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2
      (Or.inr (Or.inl rfl))
  have hCEFDAconn : EdgeConnectedIn ((((C ∪ E) ∪ F) ∪ D) ∪ A) :=
    connected_union_adjacent hCEFDconn hA
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hCA.1))) hCA.2 (Or.inl rfl)
  have hAll : EdgeConnectedIn (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) :=
    connected_union_adjacent hCEFDAconn hB (Finset.mem_union_left _ (Finset.mem_union_right _ hDB.1)) hDB.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hEq : (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = core := by
    change (((((C ∪ E) ∪ F) ∪ D) ∪ A) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)
end FLatticePaper.Tiles.Even233CoreConnectivity
