import FLatticePaper.Tiles.Even123ArithmeticReader
import FLatticePaper.Tiles.SeamSymm

/-! An arithmetic reader and bounds for the six actual standard-copy cell cores. -/
namespace FLatticePaper.Tiles.Even123CoreReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause Even123TightCoverage Even123ArithmeticReader

/-- The six unmodified standard-copy cell cores. -/
def core : CellTile :=
    shift (cellTileOf oddParent) 0 ∪ shift (cellTileOf oddParent) (15,35) ∪
    shift (cellTileOf evenParent) (10,4) ∪ shift (cellTileOf evenParent) (20,16) ∪
    shift (cellTileOf evenParent) (-3,7) ∪ shift (cellTileOf evenParent) (7,19)

/-- Four-corner Boolean tests for each parent. -/
def oddCell (c : GInt) : Bool := decide
  (oddRead c ∧ oddRead (c + gOne) ∧ oddRead (c + gI) ∧ oddRead (c + (gOne + gI)))
def evenCell (c : GInt) : Bool := decide
  (evenRead c ∧ evenRead (c + gOne) ∧ evenRead (c + gI) ∧ evenRead (c + (gOne + gI)))

theorem oddCell_iff (c : GInt) : c ∈ cellTileOf oddParent ↔ oddCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,oddCell,decide_eq_true_eq,← odd_iff]

theorem evenCell_iff (c : GInt) : c ∈ cellTileOf evenParent ↔ evenCell c = true := by
  simp only [SubCriteria.mem_cellTileOf_iff,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,evenCell,decide_eq_true_eq,← even_iff]

/-- Test whether a cell belongs to at least one standard-copy core. -/
def coreRead (c : GInt) : Bool :=
  oddCell c || oddCell (c - (15,35)) ||
  evenCell (c - (10,4)) || evenCell (c - (20,16)) || evenCell (c - (-3,7)) || evenCell (c - (7,19))

theorem core_iff (c : GInt) : c ∈ core ↔ coreRead c = true := by
  simp only [core,Finset.mem_union,mem_shift,sub_zero,oddCell_iff,evenCell_iff,
    coreRead,Bool.or_eq_true,or_assoc]

/-- Coarse integer bounds for the actual odd parent. -/
theorem odd_bounds (z : GInt) (h : oddRead z) :
    -2 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2 ∧ z.2 ≤ 10 := by
  by_cases hp : (z.1 + z.2) % 2 = 0 <;> simp [oddRead,hp] at h <;> omega

/-- Coarse integer bounds for the actual even parent. -/
theorem even_bounds (z : GInt) (h : evenRead z) :
    -7 ≤ z.1 ∧ z.1 ≤ 13 ∧ 0 ≤ z.2 ∧ z.2 ≤ 22 := by
  by_cases hp : (z.1 + z.2) % 2 = 0 <;> simp [evenRead,hp] at h <;> omega

/-- The six-copy site chart gives a finite box without evaluating the site finset. -/
theorem site_bounds (z : GInt) (h : siteProp z) :
    -10 ≤ z.1 ∧ z.1 ≤ 33 ∧ 0 ≤ z.2 ∧ z.2 ≤ 45 := by
  simp only [siteProp] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub,Prod.snd_sub] at hh
  all_goals omega

/-- Every tight cell lies in the corresponding finite box. -/
theorem tight_bounds (c : GInt) (hc : c ∈ tight) :
    -10 ≤ c.1 ∧ c.1 ≤ 32 ∧ 0 ≤ c.2 ∧ c.2 ≤ 44 := by
  have h := (tight_iff c).mp hc
  simp only [cellRead,Bool.and_eq_true,siteRead,decide_eq_true_eq,and_assoc] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2
  simp only [Prod.fst_add,Prod.snd_add,gOne,gI] at h3
  omega

end FLatticePaper.Tiles.Even123CoreReader
