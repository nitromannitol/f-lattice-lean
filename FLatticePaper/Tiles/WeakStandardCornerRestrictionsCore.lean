import FLatticePaper.Tiles.GlueStringDecomp
import FLatticePaper.Tiles.SurgicalAffineChain

/-! The full field values on the four corner tiles of a weak standard odometer. -/

namespace FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SiteStrings SurgicalWeak

/-- The field on the entire placed corner is a translated base odometer,
with a linear term and a constant. -/
def CornerRestriction (F : Site → ℤ) (t : ZTile × Site) : Prop :=
  ∃ b : Site, ∃ c : ℤ, ∀ x ∈ placedSites [t],
    F x = zTileOdo t.1 (x - t.2) + b.1 * x.1 + b.2 * x.2 + c

/-- The four full restrictions are on corners A, B, C and D. -/
def CornerRestrictions (w : Word) (even : Bool) (F : Site → ℤ) : Prop :=
  let t := cornerTiles (hWordOf w even) (vWordOf w even) 0
  CornerRestriction F t.1 ∧ CornerRestriction F t.2.1 ∧
    CornerRestriction F t.2.2.1 ∧ CornerRestriction F t.2.2.2

/-- The local witness in a respected string gives the whole restriction to any of its tiles. -/
private theorem corner_restriction_of_tile {o : Orientation} {rev : Bool}
    {ts : List (ZTile × Site)} {F : Site → ℤ} {t : ZTile × Site}
    (h : RespectsTiles o rev ts F) (ht : t ∈ ts) : CornerRestriction F t := by
  obtain ⟨P, rfl, hv, -⟩ := h
  obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht
  have hp : P.tile k = t := by
    simpa only [PTFamily.tile, List.getD_eq_getElem _ _ hk] using hkt
  refine ⟨P.a k, P.b k, fun x hx => ?_⟩
  have hx' : x ∈ P.dom k := by
    simpa only [PTFamily.dom, hp, placedSites_single] using hx
  simpa only [PTFamily.odo, hp] using hv k hk x hx'

/-- The anchored horizontal strings supply the actual four corner fields. -/
theorem corner_restrictions_of_respects (w : Word) (even : Bool) (T : Finset Site) (F : Site → ℤ)
    (h : RespectsAnchored T (hWordOf w even) (vWordOf w even) F) : CornerRestrictions w even F := by
  let hF := hStringAt (hWordOf w even) 0
  let hR := hRevStringAt (hWordOf w even).reverse (lastPosOf (vRevStringAt (vWordOf w even).reverse 0))
  have ends (ts : List (ZTile × Site)) (hn : ts ≠ []) :
      ts.headD (.zero, 0) ∈ ts ∧ ts.getLastD (.zero, 0) ∈ ts := by
    cases ts with
    | nil => exact (hn rfl).elim
    | cons t ts =>
      refine ⟨by simp, ?_⟩
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
      exact List.getLast_mem (by simp)
  have hne := GlueStringDecomp.hWord_ne w even
  have hFne : hF ≠ [] := GlueStringDecomp.hStringAt_ne _ _ hne
  have hRne : hR ≠ [] := GlueStringDecomp.hRevStringAt_ne _ _ (by simpa using hne)
  obtain ⟨hA, hB⟩ := ends hF hFne
  obtain ⟨hD, hC⟩ := ends hR hRne
  exact ⟨corner_restriction_of_tile h.2.1 hA, corner_restriction_of_tile h.2.1 hB,
    corner_restriction_of_tile h.2.2.1 hC, corner_restriction_of_tile h.2.2.1 hD⟩

/-- A translated parent corner with an added affine term carries its full corner restriction. -/
theorem corner_restriction_translate (F G : Site → ℤ) (t : ZTile × Site) (v a : Site) (k : ℤ)
    (h : CornerRestriction F t)
    (hval : ∀ x ∈ placedSites [(t.1, t.2 + v)], G x = F (x - v) + a.1 * x.1 + a.2 * x.2 + k) :
    CornerRestriction G (t.1, t.2 + v) := by
  obtain ⟨b, c, hb⟩ := h
  refine ⟨b + a, c + k - (b.1 * v.1 + b.2 * v.2), fun x hx => ?_⟩
  have hsites : placedSites [(t.1, t.2 + v)] = (placedSites [t]).map (· + v) := by
    simp [placedSites_single, List.map_map, Function.comp_def, add_assoc]
  have hx' : x - v ∈ placedSites [t] := by
    rw [hsites] at hx
    exact (chain_mem_map_add_iff _ _ _).mp hx
  have hsub : x - v - t.2 = x - (t.2 + v) := by abel
  change G x = zTileOdo t.1 (x - (t.2 + v)) + (b + a).1 * x.1 + (b + a).2 * x.2 +
    (c + k - (b.1 * v.1 + b.2 * v.2))
  rw [hval x hx, hb (x - v) hx', hsub]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

/-- The computed tile affine factor is the linear coefficient of the actual restriction. -/
theorem corner_restriction_affine (F : Site → ℤ) (t : ZTile × Site) (h : CornerRestriction F t) :
    ∃ b : Site, ∃ c : ℤ,
      (∀ x ∈ placedSites [t], F x = zTileOdo t.1 (x - t.2) + b.1 * x.1 + b.2 * x.2 + c) ∧
      tileAffine F t = ((b.1 : ℚ), (b.2 : ℚ)) := by
  obtain ⟨b, c, hb⟩ := h
  refine ⟨b, c, hb, ?_⟩
  let P : PTFamily := ⟨[t], fun _ => b, fun _ => c⟩
  have he : ∀ x ∈ P.dom 0, F x = P.odo 0 x := by
    intro x hx
    have hx' : x ∈ placedSites [t] := by
      simpa [P, PTFamily.dom, PTFamily.tile, placedSites_single] using hx
    exact hb x hx'
  exact tileAffine_family P F 0 he (unitSquares_tileShape_ne t.1)

end FLatticePaper.Tiles.WeakStandardCornerRestrictionsCore
