import FLatticePaper.Tiles.MixedVerticalStrands
import FLatticePaper.Tiles.AltItem4Rot

/-! # Quarter-turn transport of the grade strips at mixed contacts -/

namespace FLatticePaper.Tiles.StackedStripRotation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction MixedCompatEdges MixedCompatGeneral

/-- The side of a normalized standard parent after the counterclockwise turn. -/
def turnSide : Side → Side
  | .hPlus => .vPlus
  | .hMinus => .vMinus
  | .vPlus => .hMinus
  | .vMinus => .hPlus

/-- Normalized rotation of a site in the parent of fraction `f`. -/
def turnSite (f : Fraction) (z : Site) : Site := mulI z - tF f

private theorem turnSite_eq (f : Fraction) (z : Site) :
    turnSite f z = mulI z - (mulI (texV2 f) + (0, 1)) := by
  ext <;> simp [turnSite, tF, tV, mulI, texV2]
  all_goals ring

/-- The old and new horizontal strips exchange roles under rotation, with the
normalizations determined by the actual pair of vectors. -/
private theorem side_rotate (f : Fraction) (X : Site) (A B : Site → Prop) (s : Side)
    (z : Site) (hs : onSide A B X (texV2 f) s z) :
    onSide B A (-mulI (texV2 f)) (mulI X) (turnSide s) (turnSite f z) := by
  cases s
  · change A z at hs
    change ∃ y, A y ∧ turnSite f z = mulI y + (-mulI (texV2 f) - (0, 1))
    refine ⟨z, hs, ?_⟩
    rw [turnSite_eq]
    abel
  · change A (D X (texV2 f) - z) at hs
    change ∃ y, A y ∧ D (-mulI (texV2 f)) (mulI X) - turnSite f z =
      mulI y + (-mulI (texV2 f) - (0, 1))
    refine ⟨D X (texV2 f) - z, hs, ?_⟩
    rw [turnSite_eq]
    ext <;> simp [D, mulI] <;> ring
  · change ∃ y, B y ∧ z = mulI y + (X - (0, 1)) at hs
    obtain ⟨y, hy, rfl⟩ := hs
    change B (D (-mulI (texV2 f)) (mulI X) -
      turnSite f (mulI y + (X - (0, 1))))
    have h :
        D (-mulI (texV2 f)) (mulI X) - turnSite f (mulI y + (X - (0, 1))) = y := by
      rw [turnSite_eq]
      ext <;> simp [D, mulI] <;> ring
    rwa [h]
  · change ∃ y, B y ∧ D X (texV2 f) - z = mulI y + (X - (0, 1)) at hs
    obtain ⟨y, hy, he⟩ := hs
    have hz : z = D X (texV2 f) - (mulI y + (X - (0, 1))) := by
      rw [← he]
      abel
    change B (turnSite f z)
    have h : turnSite f z = y := by
      rw [hz, turnSite_eq]
      ext <;> simp [D, mulI] <;> ring
    rwa [h]

/-- An odd-parent grade strip turns to the paired even-parent grade strip. -/
theorem odd_strip_rotate (u : Word) (s : Side) (z : Site) (hs : OS u s z) :
    ES (swapW u) (turnSide s) (turnSite (fracOdd u) z) := by
  have hf : fracEven (swapW u) = (fracOdd u).rotate := AltItem4.curE_swapW u
  have hv := AltItem4.texV_rot_odd (fracOdd u) (parentsAt_valid u).current_odd_parity
  change onSide (evenStrip (swapW u)) (oddStrip (swapW (swapW u)))
    (texV1Even (fracEven (swapW u))) (texV2 (fracEven (swapW u)))
    (turnSide s) (turnSite (fracOdd u) z)
  rw [AltRotStep.swapW_swapW, hf, hv.1, hv.2]
  exact side_rotate (fracOdd u) (XO u) _ _ s z hs

/-- An even-parent grade strip turns to the paired odd-parent grade strip. -/
theorem even_strip_rotate (v : Word) (s : Side) (z : Site) (hs : ES v s z) :
    OS (swapW v) (turnSide s) (turnSite (fracEven v) z) := by
  have hf : fracOdd (swapW v) = (fracEven v).rotate := AltItem4.curO_swapW v
  have hv := AltItem4.texV_rot_even (fracEven v) (parentsAt_valid v).current_even_parity
  change onSide (oddStrip (swapW v)) (evenStrip (swapW (swapW v)))
    (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v)))
    (turnSide s) (turnSite (fracEven v) z)
  rw [AltRotStep.swapW_swapW, hf, hv.1, hv.2]
  exact side_rotate (fracEven v) (XE v) _ _ s z hs

end FLatticePaper.Tiles.StackedStripRotation
