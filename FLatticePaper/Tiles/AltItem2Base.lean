import FLatticePaper.Construction.PropBaseCases
import FLatticePaper.Tiles.CommonExtension
import FLatticePaper.Tiles.BaseAltEmpty
import FLatticePaper.Tiles.BaseAltThree
import FLatticePaper.Tiles.BaseAltTwo

/-! # Coverage by the alternate base tiles

The paper's alternate base tiles cover the plane in the modified deck of
both current fractions, with the base charts placed at their actual anchors. -/

namespace FLatticePaper.Tiles.AltItem2Base

open FLatticePaper.Farey FLatticePaper.Construction
open Standard (IsBase)
open PaperAltBase (paperAltBaseTiles)
open SurgicalAltTiles (AltItem2Covers altOddTile altEvenTile)
open BaseTileProps (cur_odd_three cur_even_three cur_odd_two cur_even_two)

/-- Translating every representative preserves coverage by the same deck. -/
private theorem cover_of_translated_representatives (F : Fraction) (S : Set Site)
    (T : Standard.Tile) (a : Site)
    (hcover : ∀ z : Site, ∃ y ∈ S, ∃ i j : ℤ, z = y + F.modifiedDeck.combine i j)
    (hplaced : ∀ y ∈ S, y + a ∈ T) : AltItem2Covers T F.num F.den := by
  intro z
  obtain ⟨y, hy, i, j, hz⟩ := hcover (z - a)
  refine ⟨y + a, hplaced y hy, F.modifiedDeck.combine i j, ?_, ?_⟩
  · rw [paperLattice_eq_combine]
    exact ⟨i, j, rfl⟩
  · calc
      z = (z - a) + a := by abel
      _ = (y + a) + F.modifiedDeck.combine i j := by rw [hz]; abel

/-- The two actual alternate tiles at the empty word cover their respective decks. -/
theorem covers_empty :
    AltItem2Covers (altOddTile paperAltBaseTiles [])
      ((parentsAt []).current .odd).num ((parentsAt []).current .odd).den ∧
    AltItem2Covers (altEvenTile paperAltBaseTiles [])
      ((parentsAt []).current .even).num ((parentsAt []).current .even).den := by
  constructor
  · have hfrac : (parentsAt ([] : Word)).current .odd =
        Fraction.rotate (⟨1, 3⟩ : Fraction) := by
      simpa using (cur_odd_two 0).trans (rotate_stair_fraction 0).symm
    rw [hfrac]
    apply cover_of_translated_representatives _ (paperNearStairAltTile 3) _ ((0 : ℤ), -1)
      (near_alt_stair_cover (d := 3) (by norm_num))
    intro y hy
    change y + ((0 : ℤ), -1) ∈ BaseAltEmpty.oddO.dom
    rw [BaseAltEmpty.oddO_mem]
    have he : y + ((0 : ℤ), -1) + ((0 : ℤ), 1) = y := by
      ext <;> simp
    rw [he]
    exact hy
  · have hfrac : (parentsAt ([] : Word)).current .even = (⟨1, 3⟩ : Fraction) := by
      simpa using cur_even_three 0
    rw [hfrac]
    apply cover_of_translated_representatives _ (paperStairAltTile 3) _ 0
      (prop_base_cases_alternate_cover_odd (d := 3) (by norm_num))
    intro y hy
    change y + 0 ∈ BaseAltEmpty.evenE.dom
    rw [BaseAltEmpty.evenE_mem]
    simpa using hy

/-- The two alternate tiles of every nonempty pure-three word cover their decks. -/
theorem covers_three (k : ℕ) :
    AltItem2Covers (altOddTile paperAltBaseTiles (List.replicate (k + 1) Digit.three))
      ((parentsAt (List.replicate (k + 1) Digit.three)).current .odd).num
      ((parentsAt (List.replicate (k + 1) Digit.three)).current .odd).den ∧
    AltItem2Covers (altEvenTile paperAltBaseTiles (List.replicate (k + 1) Digit.three))
      ((parentsAt (List.replicate (k + 1) Digit.three)).current .even).num
      ((parentsAt (List.replicate (k + 1) Digit.three)).current .even).den := by
  constructor
  · rw [cur_odd_three]
    apply cover_of_translated_representatives _
      (paperLadderAltTile (2 * ((k + 1 : ℕ) : ℤ) + 2)) _ ((1 : ℤ), 1)
      (prop_base_cases_alternate_cover_even (by constructor <;> omega))
    intro y hy
    change y + ((1 : ℤ), 1) ∈ (BaseAltThree.oddT (k + 1)).dom
    rw [BaseAltThree.oddT_mem (k + 1) (by omega)]
    simpa using hy
  · rw [cur_even_three]
    apply cover_of_translated_representatives _
      (paperStairAltTile (2 * ((k + 1 : ℕ) : ℤ) + 3)) _ 0
      (prop_base_cases_alternate_cover_odd (by constructor <;> omega))
    intro y hy
    change y + 0 ∈ (BaseAltThree.evenT (k + 1)).dom
    rw [BaseAltThree.evenT_mem (k + 1) (by omega)]
    simpa using hy

/-- The two alternate tiles of every nonempty pure-two word cover their decks. -/
theorem covers_two (k : ℕ) :
    AltItem2Covers (altOddTile paperAltBaseTiles (List.replicate (k + 1) Digit.two))
      ((parentsAt (List.replicate (k + 1) Digit.two)).current .odd).num
      ((parentsAt (List.replicate (k + 1) Digit.two)).current .odd).den ∧
    AltItem2Covers (altEvenTile paperAltBaseTiles (List.replicate (k + 1) Digit.two))
      ((parentsAt (List.replicate (k + 1) Digit.two)).current .even).num
      ((parentsAt (List.replicate (k + 1) Digit.two)).current .even).den := by
  constructor
  · have hfrac : (parentsAt (List.replicate (k + 1) Digit.two)).current .odd =
        Fraction.rotate (⟨1, 2 * ((k + 1 : ℕ) : ℤ) + 3⟩ : Fraction) := by
      rw [cur_odd_two, rotate_stair_fraction]
    rw [hfrac]
    apply cover_of_translated_representatives _
      (paperNearStairAltTile (2 * ((k + 1 : ℕ) : ℤ) + 3)) _ ((0 : ℤ), -1)
      (near_alt_stair_cover (by constructor <;> omega))
    intro y hy
    change y + ((0 : ℤ), -1) ∈ (BaseAltTwo.oddW (k + 1)).dom
    rw [BaseAltTwo.oddW_mem (k + 1) (by omega)]
    have he : y + ((0 : ℤ), -1) + ((0 : ℤ), 1) = y := by
      ext <;> simp
    rw [he]
    exact hy
  · have hfrac : (parentsAt (List.replicate (k + 1) Digit.two)).current .even =
        Fraction.rotate (⟨1, 2 * (k : ℤ) + 4⟩ : Fraction) := by
      rw [cur_even_two, rotate_ladder_fraction]
      congr 1
    rw [hfrac]
    apply cover_of_translated_representatives _
      (paperNearLadderAltTile (2 * (k : ℤ) + 4)) _ ((0 : ℤ), -1)
      (near_alt_ladder_cover (by constructor <;> omega))
    intro y hy
    change y + ((0 : ℤ), -1) ∈ (BaseAltTwo.evenW (k + 1)).dom
    rw [BaseAltTwo.evenW_mem (k + 1) (by omega)]
    have he : 2 * ((k + 1 : ℕ) : ℤ) + 2 = 2 * (k : ℤ) + 4 := by push_cast; ring
    rw [he]
    have hs : y + ((0 : ℤ), -1) + ((0 : ℤ), 1) = y := by
      ext <;> simp
    rw [hs]
    exact hy

/-- Both literal item-two coverage clauses hold at every base word. -/
theorem altItem2_base (w : Word) (hw : IsBase w) :
    AltItem2Covers (altOddTile paperAltBaseTiles w)
      ((parentsAt w).current .odd).num ((parentsAt w).current .odd).den ∧
    AltItem2Covers (altEvenTile paperAltBaseTiles w)
      ((parentsAt w).current .even).num ((parentsAt w).current .even).den := by
  rcases hw with rfl | hthree | htwo
  · exact covers_empty
  · have hrep : w = List.replicate w.length Digit.three :=
      List.eq_replicate_iff.mpr ⟨rfl, hthree⟩
    cases hk : w.length with
    | zero =>
      have hnil : w = [] := List.length_eq_zero_iff.mp hk
      subst w
      exact covers_empty
    | succ k =>
      have hword : w = List.replicate (k + 1) Digit.three := by simpa [hk] using hrep
      rw [hword]
      exact covers_three k
  · have hrep : w = List.replicate w.length Digit.two :=
      List.eq_replicate_iff.mpr ⟨rfl, htwo⟩
    cases hk : w.length with
    | zero =>
      have hnil : w = [] := List.length_eq_zero_iff.mp hk
      subst w
      exact covers_empty
    | succ k =>
      have hword : w = List.replicate (k + 1) Digit.two := by simpa [hk] using hrep
      rw [hword]
      exact covers_two k

end FLatticePaper.Tiles.AltItem2Base
