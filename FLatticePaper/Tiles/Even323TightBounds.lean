import FLatticePaper.Tiles.Even323TightCoverage
import FLatticePaper.Tiles.Even313TightBounds

/-! Analytic bounds for the actual even [three,two,three] boundary and tight tile. -/
namespace FLatticePaper.Tiles.Even323TightBounds
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction AlternateBoundaryIntersection

def oddParent : Tile := (stateAt [Digit.three,Digit.two,Digit.three]).tOdd
def evenParent : Tile := (stateAt [Digit.three,Digit.two,Digit.three]).tEven

theorem parent_registers : (parentsAt [Digit.three,Digit.two,Digit.three]).odd = ⟨1,4⟩ ∧
    (parentsAt [Digit.three,Digit.two,Digit.three]).even = ⟨3,11⟩ ∧
    phase [Digit.three,Digit.two,Digit.three] = 0 := ⟨rfl,rfl,rfl⟩

theorem parent_words : oddParent = oddTile [Digit.three] ∧
    evenParent = evenTile [Digit.three,Digit.two] := by
  constructor
  · change (stateAt (([Digit.three] ++ [Digit.two]) ++ [Digit.three])).tOdd = oddTile [Digit.three]
    rw [tOdd_snoc_three,tOdd_snoc_two]
  · change (stateAt ([Digit.three,Digit.two] ++ [Digit.three])).tEven = evenTile [Digit.three,Digit.two]
    rw [tEven_snoc_three]

theorem odd_word_fraction : SiteInduction.curO [Digit.three] = (⟨1,4⟩ : Fraction) := rfl

theorem even_word_fraction : SiteInduction.curE [Digit.three,Digit.two] = (⟨3,11⟩ : Fraction) := rfl

theorem odd_parent_iff (z : GInt) : z ∈ oddParent ↔ InH (⟨1,4⟩ : Fraction) z := by
  rw [parent_words.1]
  simpa only [odd_word_fraction] using SubOddCopy.mem_oddTile_iff [Digit.three] z

theorem even_parent_iff (z : GInt) : z ∈ evenParent ↔ InH (⟨3,11⟩ : Fraction) z := by
  rw [parent_words.2]
  simpa only [even_word_fraction] using SubEvenCopy.mem_evenTile_iff [Digit.three,Digit.two] z

theorem doubling_shifts :
    SurgicalDict.altShifts (phase [Digit.three,Digit.two,Digit.three] == 1)
      (texV2 (parentsAt [Digit.three,Digit.two,Digit.three]).odd)
      (texV1Even (parentsAt [Digit.three,Digit.two,Digit.three]).even) =
        ((8,8),(-14,2)) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem parent_families :
    SurgicalAltTiles.altEvenPFam [Digit.three,Digit.two,Digit.three] =
      [shift oddParent (11,3), shift oddParent (-22,16)] ∧
    SurgicalAltTiles.altEvenQFam [Digit.three,Digit.two,Digit.three] =
      [shift (SurgicalDict.doubled evenParent (-14,2)) 0,
       shift (SurgicalDict.doubled evenParent (-14,2)) (5,7)] := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem required_iff (z : GInt) : z ∈ evenBoundaryPiece [Digit.three,Digit.two,Digit.three] ↔
    z - (11,3) ∈ oddParent ∨ z - (-22,16) ∈ oddParent ∨
    z ∈ evenParent ∨ z - (-14,2) ∈ evenParent ∨
    z - (5,7) ∈ evenParent ∨ z - (-9,9) ∈ evenParent := by
  change z ∈ tileUnion (SurgicalAltTiles.altEvenPFam [Digit.three,Digit.two,Digit.three] ++
    SurgicalAltTiles.altEvenQFam [Digit.three,Digit.two,Digit.three]) ↔ _
  rw [parent_families.1,parent_families.2]
  have h : z - (5,7) - (-14,2) = z - (-9,9) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  simp only [tileUnion,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    Finset.union_empty,Finset.mem_union,mem_shift,SurgicalDict.doubled,sub_zero,h,or_assoc]

theorem odd_bounds (z : GInt) (h : InH (⟨1,4⟩ : Fraction) z) :
    -3 ≤ z.1 ∧ z.1 ≤ 9 ∧ 0 ≤ z.2 ∧ z.2 ≤ 6 :=
  Even313TightBounds.odd_bounds z h

theorem even_bounds (z : GInt) (h : InH (⟨3,11⟩ : Fraction) z) :
    -7 ≤ z.1 ∧ z.1 ≤ 11 ∧ 0 ≤ z.2 ∧ z.2 ≤ 16 := by
  norm_num [InH,aOf,lOf,tOf,tCo,sCo,SiteInduction.muOf] at h
  by_cases hp : (z.1 + z.2) % 2 = 0 <;>
    by_cases hy : z.2 = -1 <;> (try simp [hy] at h) <;> omega

theorem site_bounds (z : GInt) (h : z ∈ evenBoundaryPiece [Digit.three,Digit.two,Digit.three]) :
    -25 ≤ z.1 ∧ z.1 ≤ 20 ∧ 0 ≤ z.2 ∧ z.2 ≤ 25 := by
  rw [required_iff] at h
  simp only [odd_parent_iff,even_parent_iff] at h
  rcases h with h | h | h | h | h | h
  all_goals first | have hh := odd_bounds _ h | have hh := even_bounds _ h
  all_goals try simp only [Prod.fst_sub,Prod.snd_sub] at hh
  all_goals omega

theorem tight_bounds (c : GInt)
    (hc : c ∈ cellTileOf (evenBoundaryPiece [Digit.three,Digit.two,Digit.three])) :
    -25 ≤ c.1 ∧ c.1 ≤ 19 ∧ 0 ≤ c.2 ∧ c.2 ≤ 24 := by
  have h := (SubCriteria.mem_cellTileOf_iff _ _).mp hc
  simp only [cellCorners,Finset.insert_subset_iff,Finset.singleton_subset_iff] at h
  have h0 := site_bounds c h.1
  have h3 := site_bounds (c + (gOne + gI)) h.2.2.2
  simp only [Prod.fst_add,Prod.snd_add,gOne,gI] at h3
  omega
end FLatticePaper.Tiles.Even323TightBounds
