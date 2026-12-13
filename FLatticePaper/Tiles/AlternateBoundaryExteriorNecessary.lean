import FLatticePaper.Tiles.AlternateBoundaryIntersection
import FLatticePaper.Tiles.CellConnectivity

/-! Word `12` needs exterior vertices for a connected realization of its prescribed intersection. -/

namespace FLatticePaper.Tiles.AlternateBoundaryExteriorNecessary

open FLatticePaper.Farey
open AlternateBoundaryIntersection

private abbrev required := evenBoundaryPiece [.one, .two]

set_option maxRecDepth 8192 in
private theorem lower_row : ∀ z ∈ required, z.2 = 11 → z.1 < 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem upper_row : ∀ z ∈ required, z.2 = 12 → 0 < z.1 := by
  decide +kernel

private theorem no_middle {T : CellTile} (h : T.vertices = required) {c : GInt} (hc : c ∈ T) :
    c.2 ≠ 11 := by
  intro hy
  have h₁ : c ∈ required := h ▸ Finset.mem_biUnion.mpr ⟨c, hc, by simp [cellCorners]⟩
  have h₂ : c + gI ∈ required := h ▸ Finset.mem_biUnion.mpr ⟨c, hc, by simp [cellCorners]⟩
  have hx := lower_row c h₁ hy
  have hx' := upper_row (c + gI) h₂ (by simp [gI, hy])
  simp [gI] at hx'
  omega

private theorem lower_preserved {T : CellTile} (h : T.vertices = required) {c d : GInt}
    (hp : Relation.ReflTransGen (CellRel T) c d) (hc : c.2 ≤ 10) : d.2 ≤ 10 := by
  induction hp with
  | refl => exact hc
  | tail _ hstep ih =>
    obtain ⟨_, hy, hstep⟩ := hstep
    have hno := no_middle h hy
    rcases hstep with rfl | rfl | rfl | rfl
    all_goals simp only [gOne, gI, Prod.snd_add, Prod.snd_sub] at hno ⊢
    all_goals omega

set_option maxRecDepth 8192 in
/-- The exact prescribed vertex union of the even child of word `12` has no edge-connected cell realization. -/
theorem requires_exterior {T : CellTile} (hT : EdgeConnected T) : T.vertices ≠ required := by
  intro h
  have h₀ : (0, 0) ∈ required := by decide +kernel
  have h₁ : (1, 13) ∈ required := by decide +kernel
  obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (h.symm ▸ h₀ : (0, 0) ∈ T.vertices)
  obtain ⟨d, hd, hzd⟩ := Finset.mem_biUnion.mp (h.symm ▸ h₁ : (1, 13) ∈ T.vertices)
  have hlo : c.2 ≤ 10 := by
    simp only [cellCorners, gOne, gI, Finset.mem_insert, Finset.mem_singleton] at hzc
    rcases hzc with hzc | hzc | hzc | hzc
    all_goals have h' := congrArg Prod.snd hzc
    all_goals simp at h'
    all_goals omega
  have hhi : 12 ≤ d.2 := by
    simp only [cellCorners, gOne, gI, Finset.mem_insert, Finset.mem_singleton] at hzd
    rcases hzd with hzd | hzd | hzd | hzd
    all_goals have h' := congrArg Prod.snd hzd
    all_goals simp at h'
    all_goals omega
  have := lower_preserved h (hT c hc d hd) hlo
  omega

end FLatticePaper.Tiles.AlternateBoundaryExteriorNecessary
