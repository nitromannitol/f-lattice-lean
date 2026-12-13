import FLatticePaper.Tiles.Even211RequiredMembershipChart

/-! A compact executable reader for the actual even [two,one,one] aperture cells. -/
namespace FLatticePaper.Tiles.Even211ArithmeticReader
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause AlternateEvenTwoOneOneCoverCondition Even211PlacedFamilies
open Even211RequiredMembershipChart

/-- The exact normalized near-ladder predicate for the standard 4-ladder. -/
def ladderRead (z : GInt) : Prop :=
  let x := z - (0,-1)
  (((x.1 = -1 ∧ x.2 = 2 * 4 + 1) ∨ (x.1 = 4 + 1 ∧ x.2 = 4 - 1) ∨
    (x.2 - x.1 = 4 ∧ 0 < x.1 ∧ x.1 < 4) ∨
    (-1 ≤ x.1 ∧ x.1 ≤ 4 + 1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 3 * 4 - 1 ∧
      -1 ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ 2 * 4 + 1)) ∧
    ¬((x.1 = -1 ∧ x.2 ≤ 4 + 1) ∨ (x.1 = 4 + 1 ∧ 2 * 4 - 1 ≤ x.2)))

/-- The exact normalized near-stair predicate for the standard 5-stair. -/
def stairRead (z : GInt) : Prop :=
  let x := z - (0,-1)
  (0 ≤ x.1 ∧ x.1 ≤ 5 + 1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * 5 - 1 ∧
    -1 ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ 5) ∨
    (x.1 = 0 ∧ x.2 = 5 + 1) ∨ (x.1 = 5 + 1 ∧ x.2 = 5 - 1)

instance (z : GInt) : Decidable (ladderRead z) := by unfold ladderRead; infer_instance
instance (z : GInt) : Decidable (stairRead z) := by unfold stairRead; infer_instance

theorem ladder_iff (z : GInt) : z ∈ nladderN 4 ↔ ladderRead z := by
  change z ∈ shift (nladderF 4) (0,-1) ↔ _
  rw [mem_shift]
  exact mem_nladderF (by norm_num) _

theorem stair_iff (z : GInt) : z ∈ nstairN 5 ↔ stairRead z := by
  change z ∈ shift (nstairF 5) (0,-1) ↔ _
  rw [mem_shift]
  exact mem_nstairF (by norm_num) _

/-- Arithmetic readers for the two actual standard parents. -/
def oddRead (z : GInt) : Prop :=
  ladderRead (z - (6,4)) ∨ ladderRead (z - (11,7)) ∨
  ladderRead (z - (-1,5)) ∨ ladderRead (z - (4,8)) ∨
  stairRead z ∨ stairRead (z - (8,14))
def evenRead (z : GInt) : Prop :=
  ladderRead (z - (6,4)) ∨ ladderRead (z - (-2,10)) ∨ stairRead z ∨
  stairRead (z - (-1,5)) ∨ stairRead (z - (3,11)) ∨ stairRead (z - (2,16))
instance (z : GInt) : Decidable (oddRead z) := by unfold oddRead; infer_instance
instance (z : GInt) : Decidable (evenRead z) := by unfold evenRead; infer_instance

/-- Arithmetic reader for the actual required-site union, without evaluating the finset. -/
def siteProp (z : GInt) : Prop :=
  oddRead (z - (11,7)) ∨ oddRead (z - (-18,24)) ∨ evenRead z ∨
  evenRead (z - (-14,6)) ∨ evenRead (z - (13,23)) ∨ evenRead (z - (-1,29))
instance (z : GInt) : Decidable (siteProp z) := by unfold siteProp; infer_instance

def siteRead (z : GInt) : Bool := decide (siteProp z)

theorem site_iff (z : GInt) : z ∈ required ↔ siteRead z = true := by
  rw [required_iff]
  simp only [siteRead, decide_eq_true_eq, siteProp, oddRead, evenRead,
    odd_parent_iff, even_parent_iff, ladder_iff, stair_iff]

/-- The six removed cells are one short vertical integer interval. -/
theorem aperture_iff (c : GInt) : c ∈ aperture ↔ c.1 = -4 ∧ 12 ≤ c.2 ∧ c.2 ≤ 17 := by
  rcases c with ⟨x,y⟩
  simp only [aperture, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Four corner reads and the literal six-cell aperture exclusion. -/
def cellRead (c : GInt) : Bool :=
  siteRead c && siteRead (c + gOne) && siteRead (c + gI) &&
    siteRead (c + (gOne + gI)) && decide (¬(c.1 = -4 ∧ 12 ≤ c.2 ∧ c.2 ≤ 17))

theorem candidate_iff (c : GInt) : c ∈ candidate ↔ cellRead c = true := by
  change c ∈ cellTileOf required \ aperture ↔ _
  simp only [Finset.mem_sdiff, SubCriteria.mem_cellTileOf_iff, cellCorners,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, aperture_iff,
    cellRead, Bool.and_eq_true, decide_eq_true_eq, ← site_iff, and_assoc]

end FLatticePaper.Tiles.Even211ArithmeticReader
