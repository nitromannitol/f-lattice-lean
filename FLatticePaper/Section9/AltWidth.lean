import FLatticePaper.Section9.AltEvenStrip
import FLatticePaper.Section9.EvenReduction
import FLatticePaper.Tiles.AltRotStep

/-! # The width bound (9.3) of the odd alternate tile

For a non-base word the odd alternate tile is carried by the quarter turn and a translation onto the even alternate tile of the
swapped word, whose first period is `a' = (d + n, d - n)`. The coordinate `cross x B` of the odd tile becomes, up to a constant,
the coordinate `cross a' z` of the even tile, and the range of the latter is given by the strip description. -/

namespace FLatticePaper.Section9

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily CorrectedCellsBands StandardClause

/-- The quarter turn followed by the translation `tauO w` carries the odd alternate tile of `w` into the even alternate tile of
the swapped word. -/
theorem altOdd_rot_mem (w : Word) (x : Site)
    (hx : x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) :
    mulI x + AltRotStep.tauO w ∈
      SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (swapW w) := by
  rw [← (AltRotStep.altRot w).1, mem_shift, add_sub_cancel_right]
  exact Finset.mem_image.2 ⟨x, hx, rfl⟩

/-- The probe term is at most `d + max n (d - 2n)` for the first period `(d + n, d - n)`. -/
private theorem sigma_le (n d : ℤ) (hn : n ≤ d) (o : Bool) :
    cross ((d + n, d - n) : Site) (probe ((d + n, d - n) : Site) o) ≤ d + max n (d - 2 * n) := by
  have h1 : n ≤ max n (d - 2 * n) := le_max_left _ _
  have h2 : d - 2 * n ≤ max n (d - 2 * n) := le_max_right _ _
  cases o <;> simp only [probe, cross] <;> split_ifs with h <;> simp <;> omega

/-- (9.3) at a non-base word: the width of the odd alternate tile `T̂(p)`, `p = n/d` the odd child, in
`N_p(z) = [z, B]`, `B = v_{p,2}`, is at most `[A, B] + 2 max(n, d - 2n) - 2`, `A = v_{p,1}`. -/
theorem altOdd_width (w : Word) (hw : ¬ Standard.IsBase w) :
    ∀ x ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
    ∀ y ∈ SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w,
      CorrectedCellsBands.cross x (texV2 (fracOdd w)) - CorrectedCellsBands.cross y (texV2 (fracOdd w)) ≤
        CorrectedCellsBands.cross (texV1Odd (fracOdd w)) (texV2 (fracOdd w)) +
          2 * max (fracOdd w).num ((fracOdd w).den - 2 * (fracOdd w).num) - 2 := by
  intro x hx y hy
  have hw' := nonbase_swap hw
  have hrot : fracEven (swapW w) = ⟨(fracOdd w).den - (fracOdd w).num, (fracOdd w).den + (fracOdd w).num⟩ := by
    rw [fracEven_swapW, Fraction.rotate_of_odd (fracOdd_odd w)]
  have ha : vP1 (swapW w) + vQ1 (swapW w) = ((fracOdd w).den + (fracOdd w).num, (fracOdd w).den - (fracOdd w).num) := by
    rw [← AltEvenStrip.texV1Even_fracEven, hrot]
    simp [texV1Even]
  have hV : texV2 (fracEven (swapW w)) = (-2 * (fracOdd w).num, 2 * (fracOdd w).den) := by
    rw [hrot]
    simp only [texV2, Prod.mk.injEq]
    constructor <;> ring
  have hint : (fracOdd w).Interior := (parentsAt_valid w).current_interior .odd
  have hnd : (fracOdd w).num ≤ (fracOdd w).den := hint.2.le
  obtain ⟨hx1, hx2⟩ := AltEvenStrip.altEven_s_range (swapW w) hw' _ (altOdd_rot_mem w x hx)
  obtain ⟨hy1, hy2⟩ := AltEvenStrip.altEven_s_range (swapW w) hw' _ (altOdd_rot_mem w y hy)
  have hsx := sigma_le _ _ hnd (oddSite (mulI x + AltRotStep.tauO w))
  have hsy := sigma_le _ _ hnd (oddSite (mulI y + AltRotStep.tauO w))
  rw [ha] at hx1 hx2 hy1 hy2
  rw [hV] at hx2 hy2
  simp only [cross, texV1Odd, texV2, mulI, Prod.fst_add, Prod.snd_add] at hx1 hx2 hy1 hy2 hsx hsy ⊢
  linarith

end FLatticePaper.Section9
