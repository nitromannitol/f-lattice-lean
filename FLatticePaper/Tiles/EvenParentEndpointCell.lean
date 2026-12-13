import FLatticePaper.Tiles.EvenPhaseZeroACJoin
import FLatticePaper.Tiles.CellFourEven
import FLatticePaper.Tiles.SubEvenCopy

/-! The endpoint cell of a standard even parent. -/
namespace FLatticePaper.Tiles.EvenParentEndpointCell
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SiteHullEven CellFourEven CellFourTests

/-- Four-corner membership at the first-vector endpoint of a standard even tile. -/
theorem even_endpoint_cell (u : Word) :
    texV1Even (curE u) - gOne ∈ cellTileOf (evenTile u) := by
  let f := curE u
  have hp : 0 < f.num ∧ f.num < f.den := curE_pos_lt u
  have he : (f.num + f.den) % 2 = 0 := curE_num_add_den_even u
  have hpar : ¬ ((f.den - 1 + f.num) % 2 = 0) := by omega
  have ht :
      (2 * f.den - tOf f - cellK f (decide ((f.den - 1 + f.num) % 2 = 0)) ≤
        tCo f (f.den - 1, f.num) ∧
        tCo f (f.den - 1, f.num) ≤ cellK f (decide ((f.den - 1 + f.num) % 2 = 0))) ∧
      (lOf f (decide ((f.den - 1 + f.num) % 2 = 0)) ≤ sCo f (f.den - 1, f.num) ∧
        sCo f (f.den - 1, f.num) ≤
          tOf f - 2 * (f.den - f.num) - lOf f (decide ((f.den - 1 + f.num) % 2 = 0))) := by
    have htcoord : tCo f (f.den - 1, f.num) = -f.num := by
      simp only [tCo]
      ring
    have hscoord : sCo f (f.den - 1, f.num) = tOf f - f.den - f.num := by
      simp only [sCo,tOf]
      ring
    have hK : f.num ≤ max (f.den - 2 * f.num) f.num := le_max_right _ _
    have hL1 : min (f.den - f.num) (3 * f.num - f.den) ≤ f.den - f.num := min_le_left _ _
    have hL2 : min (f.den - f.num) (3 * f.num - f.den) ≤ 3 * f.num - f.den := min_le_right _ _
    have hd : 0 ≤ f.den * (f.den - 2) := mul_nonneg (by omega) (by omega)
    have hn : 0 ≤ f.num * (2 * f.den - f.num) := mul_nonneg (by omega) (by omega)
    have hT : 2 * f.den ≤ tOf f := by
      unfold tOf
      nlinarith
    simp only [hpar,decide_false,cellK,lOf,Bool.false_eq_true,ite_false,htcoord,hscoord]
    constructor <;> constructor <;> nlinarith
  have hcorners := (cell_four_tests_even f he hp.1 hp.2 (f.den - 1, f.num)).mpr ht
  rw [SubCriteria.mem_cellTileOf_iff]
  simp only [texV1Even,gOne,Prod.mk_sub_mk,cellCorners,Finset.insert_subset_iff,
    Finset.singleton_subset_iff,SubEvenCopy.mem_evenTile_iff]
  simpa [f,gI,Prod.mk_add_mk] using hcorners

/-- The exact even register of a nonbase word contains its parent endpoint cell. -/
theorem register_endpoint_cell (w : Word) (hw : ¬ IsBase w) :
    texV1Even (parentsAt w).even - gOne ∈ cellTileOf (stateAt w).tEven := by
  have hnot2 : ∃ x ∈ w, x ≠ Digit.two := by
    by_contra hn
    apply hw
    right; right
    intro x hx
    by_contra hne
    exact hn ⟨x,hx,hne⟩
  obtain ⟨u,_,ht,hf⟩ := regEven_exists w hnot2
  rw [ht,hf]
  exact even_endpoint_cell u
end FLatticePaper.Tiles.EvenParentEndpointCell
