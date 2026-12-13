import FLatticePaper.Tiles.Even313TightCoverage
import FLatticePaper.Tiles.SubOddCopy
import FLatticePaper.Tiles.SubEvenCopy
import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113CoreAttachment

/-! A connected backbone of actual placed standard parent cell cores. -/
namespace FLatticePaper.Tiles.Even313CoreConnectivity
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection
open Even113CoreConnectivity Even113CoreAttachment


/-- The actual ordinary parents and their kernel-normalized fractions. -/
def oddParent : Tile := (stateAt [Digit.three,Digit.one,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.three,Digit.one,Digit.three]).tEven

theorem parent_registers : (parentsAt [Digit.three,Digit.one,Digit.three]).odd = ⟨1,4⟩ ∧
    (parentsAt [Digit.three,Digit.one,Digit.three]).even = ⟨3,13⟩ ∧
    phase [Digit.three,Digit.one,Digit.three] = 1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem parent_words : oddParent = oddTile [Digit.three] ∧
    evenParent = evenTile [Digit.three,Digit.one] := by
  constructor
  · change (stateAt (([Digit.three] ++ [Digit.one]) ++ [Digit.three])).tOdd = oddTile [Digit.three]
    rw [tOdd_snoc_three,tOdd_snoc_one]
  · change (stateAt ([Digit.three,Digit.one] ++ [Digit.three])).tEven = evenTile [Digit.three,Digit.one]
    rw [tEven_snoc_three]

theorem odd_word_fraction : SiteInduction.curO [Digit.three] = (⟨1,4⟩ : Fraction) := rfl

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨1,4⟩ : Fraction) z := by
  rw [parent_words.1]
  simpa only [odd_word_fraction] using SubOddCopy.mem_oddTile_iff [Digit.three] z

/-- The exact even fraction obtained by the word's ordinary recurrence. -/
theorem even_word_fraction : SiteInduction.curE [Digit.three,Digit.one] = (⟨3,13⟩ : Fraction) := rfl

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨3,13⟩ : Fraction) z := by
  rw [parent_words.2]
  simpa only [even_word_fraction] using SubEvenCopy.mem_evenTile_iff [Digit.three,Digit.one] z

theorem doubling_shifts :
    SurgicalDict.altShifts (phase [Digit.three,Digit.one,Digit.three] == 1)
      (texV2 (parentsAt [Digit.three,Digit.one,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.three,Digit.one,Digit.three]).even) =
        ((-16,2),(10,8)) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The actual plain odd and doubled even parent placements. -/
theorem parent_families :
    SurgicalAltTiles.altEvenPFam [Digit.three,Digit.one,Digit.three] =
      [shift oddParent 0, shift oddParent (13,27)] ∧
    SurgicalAltTiles.altEvenQFam [Digit.three,Digit.one,Digit.three] =
      [shift (SurgicalDict.doubled evenParent (10,8)) (8,2),
       shift (SurgicalDict.doubled evenParent (10,8)) (-3,5)] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- The six actual shifted parents characterize required-site membership. -/
theorem required_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.three,Digit.one,Digit.three] ↔
    z ∈ oddParent ∨ z - (13,27) ∈ oddParent ∨
    z - (8,2) ∈ evenParent ∨ z - (18,10) ∈ evenParent ∨
    z - (-3,5) ∈ evenParent ∨ z - (7,13) ∈ evenParent := by
  change z ∈ tileUnion (SurgicalAltTiles.altEvenPFam [Digit.three,Digit.one,Digit.three] ++
    SurgicalAltTiles.altEvenQFam [Digit.three,Digit.one,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h0 : z - (8,2) - (10,8) = z - (18,10) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  have h1 : z - (-3,5) - (10,8) = z - (7,13) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,SurgicalDict.doubled,sub_zero,h0,h1,or_assoc]


/-- The actual required site set and its tight four-corner reconstruction. -/
def required : Finset GInt := evenBoundaryPiece [Digit.three,Digit.one,Digit.three]
def tight : CellTile := cellTileOf required

/-- Six actual placed standard-parent cell cores. -/
def core : CellTile :=
    shift (cellTileOf oddParent) 0 ∪ shift (cellTileOf oddParent) (13,27) ∪
    shift (cellTileOf evenParent) (8,2) ∪ shift (cellTileOf evenParent) (18,10) ∪
    shift (cellTileOf evenParent) (-3,5) ∪ shift (cellTileOf evenParent) (7,13)

/-- Four compact parent reads for a single literal cell. -/
def oddCell (c : GInt) : Bool := decide
  (InH (⟨1,4⟩ : Fraction) c ∧ InH (⟨1,4⟩ : Fraction) (c + gOne) ∧
   InH (⟨1,4⟩ : Fraction) (c + gI) ∧ InH (⟨1,4⟩ : Fraction) (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (InH (⟨3,13⟩ : Fraction) c ∧ InH (⟨3,13⟩ : Fraction) (c + gOne) ∧
   InH (⟨3,13⟩ : Fraction) (c + gI) ∧ InH (⟨3,13⟩ : Fraction) (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_parent_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_parent_iff]

/-- Each of the six placed standard cores is contained in the actual reconstruction. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent 0 ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inl (by simpa using (mem_shift.mp hz)))
  have hB : shift oddParent (13,27) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent (8,2) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))
  have hD : shift evenParent (18,10) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (-3,5) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (7,13) ⊆ required := by
    intro z hz
    exact (required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- One of the locally checked contact cells witnesses that the actual core is nonempty. -/
theorem core_nonempty : core.Nonempty := by
  have ha : ((5,5) : GInt) ∈ shift (cellTileOf oddParent) 0 := by
    rw [mem_shift,oddCell_iff]
    decide +kernel
  refine ⟨(5,5), ?_⟩
  simp only [core,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))

/-- Five checked neighboring-cell seams connect the actual placed parents. -/
theorem core_connected : EdgeConnected core := by
  let A := shift (cellTileOf oddParent) 0
  let B := shift (cellTileOf oddParent) (13,27)
  let C := shift (cellTileOf evenParent) (8,2)
  let D := shift (cellTileOf evenParent) (18,10)
  let E := shift (cellTileOf evenParent) (-3,5)
  let F := shift (cellTileOf evenParent) (7,13)
  have ho : EdgeConnected (cellTileOf oddParent) := by
    rw [parent_words.1]
    exact (StandardAll.simpleOdd_all [Digit.three]).2
  have he : EdgeConnected (cellTileOf evenParent) := by
    rw [parent_words.2]
    exact (StandardAll.simpleEven_all [Digit.three,Digit.one]).2
  have hA : EdgeConnectedIn A := connected_shift _ _ ho
  have hB : EdgeConnectedIn B := connected_shift _ _ ho
  have hC : EdgeConnectedIn C := connected_shift _ _ he
  have hD : EdgeConnectedIn D := connected_shift _ _ he
  have hE : EdgeConnectedIn E := connected_shift _ _ he
  have hF : EdgeConnectedIn F := connected_shift _ _ he
  have hAC : ((5,5) : GInt) ∈ A ∧ ((6,5) : GInt) ∈ C := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hAE : ((-2,4) : GInt) ∈ A ∧ ((-2,5) : GInt) ∈ E := by
    constructor
    · rw [mem_shift,oddCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hCF : ((4,16) : GInt) ∈ C ∧ ((5,16) : GInt) ∈ F := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hFD : ((9,24) : GInt) ∈ F ∧ ((10,24) : GInt) ∈ D := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,evenCell_iff]; decide +kernel
  have hDB : ((14,26) : GInt) ∈ D ∧ ((14,27) : GInt) ∈ B := by
    constructor
    · rw [mem_shift,evenCell_iff]; decide +kernel
    · rw [mem_shift,oddCell_iff]; decide +kernel
  have hACconn : EdgeConnectedIn (A ∪ C) :=
    connected_union_adjacent hA hC hAC.1 hAC.2 (Or.inl rfl)
  have hACEconn : EdgeConnectedIn ((A ∪ C) ∪ E) :=
    connected_union_adjacent hACconn hE (Finset.mem_union_left _ hAE.1) hAE.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hACEFconn : EdgeConnectedIn (((A ∪ C) ∪ E) ∪ F) :=
    connected_union_adjacent hACEconn hF
      (Finset.mem_union_left _ (Finset.mem_union_right _ hCF.1)) hCF.2 (Or.inl rfl)
  have hACEFDconn : EdgeConnectedIn ((((A ∪ C) ∪ E) ∪ F) ∪ D) :=
    connected_union_adjacent hACEFconn hD (Finset.mem_union_right _ hFD.1) hFD.2 (Or.inl rfl)
  have hAll : EdgeConnectedIn (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) :=
    connected_union_adjacent hACEFDconn hB (Finset.mem_union_right _ hDB.1) hDB.2
      (Or.inr (Or.inr (Or.inl rfl)))
  have hEq : (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = core := by
    change (((((A ∪ C) ∪ E) ∪ F) ∪ D) ∪ B) = (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
    ac_rfl
  exact (edgeConnected_iff _).mpr (by rw [← hEq]; exact hAll)
end FLatticePaper.Tiles.Even313CoreConnectivity
