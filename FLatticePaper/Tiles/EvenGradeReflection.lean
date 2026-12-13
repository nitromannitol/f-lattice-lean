import FLatticePaper.Tiles.StackedMixedReflection

/-! # Reflection of whole-site mixed relations -/

namespace FLatticePaper.Tiles.EvenGradeReflection

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard SiteStrings

/-- The half-turn of a finite parent site set is an involution. -/
theorem halfTurn_involution (T : Finset Site) (z : Site) :
    halfTurn T (halfTurn T z) = z := by
  ext <;> simp [halfTurn]

/-- Reflect a whole-site relation between copies through their common child half-turn. -/
theorem reflect (u v : Word) (R : Site → Site → Prop)
    (hhalf : ∀ x y, R x y → R (halfTurn (oddTile u) x) (halfTurn (evenTile v) y))
    (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hrep : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b →
      R (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile u) a') (hq : z ∈ shift (evenTile v) b') :
    R (z - a') (z - b') :=
  StackedMixedReflection.reflected_pair_of_halfTurn u v C a b a' b' R ha hb hhalf hrep z hp hq

end FLatticePaper.Tiles.EvenGradeReflection
