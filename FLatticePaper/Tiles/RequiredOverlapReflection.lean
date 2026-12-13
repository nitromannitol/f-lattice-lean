import FLatticePaper.Tiles.AltPieces

/-! # Reflection of required-copy intersections -/

namespace FLatticePaper.Tiles.RequiredOverlapReflection

open FLatticePaper.Farey FLatticePaper.Construction
open FLatticePaper.Tiles.Standard (Tile shift mem_shift IsBase stateAt)

/-- Reflect a finite set about a site-valued centre. -/
def reflect (C : Site) (K : Tile) : Tile := K.image (fun z => C - z)

/-- Reflection is an involution on membership. -/
theorem mem_reflect (C y : Site) (K : Tile) :
    y ∈ reflect C K ↔ C - y ∈ K := by
  have hinv (z : Site) : C - (C - z) = z := by
    ext <;> simp
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    simpa only [hinv] using hz
  · intro h
    exact Finset.mem_image.mpr ⟨C - y, h, hinv y⟩

/-- The forward required/full overlap and the opposite overlap correspond under the common half-turn. -/
theorem required_cross_reflect (C a b d x : Site) (K Q : Tile)
    (hQ : ∀ z, z ∈ Q ↔ C - z ∈ Q) :
    (x ∈ shift K a ∧ x ∈ shift Q b) ↔
      (C + a + b + d - x ∈ shift (reflect C K) (b + d) ∧
       C + a + b + d - x ∈ shift Q (a + d)) := by
  have hK : C + a + b + d - x - (b + d) = C - (x - a) := by abel
  have hQpos : C + a + b + d - x - (a + d) = C - (x - b) := by abel
  rw [mem_shift, mem_shift, mem_shift, mem_shift, hK, hQpos, mem_reflect]
  have hi : C - (C - (x - a)) = x - a := by abel
  rw [hi]
  exact and_congr Iff.rfl (hQ (x - b))

end FLatticePaper.Tiles.RequiredOverlapReflection
