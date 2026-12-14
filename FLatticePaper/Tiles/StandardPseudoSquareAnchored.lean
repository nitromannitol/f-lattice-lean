import FLatticePaper.Tiles.PseudoSquareRespects
import FLatticePaper.Tiles.MarksIn
import FLatticePaper.Tiles.ReflectedCoverConverse

/-! # Lemma 7.2 (b): every standard tile is a `(w_h, w_v)`-pseudo-square in the sense of Definition
1

The standard tile of the odd or even child of a word `w` is `tileOf w par`; its words are
`w_h = hWordOf w par` and `w_v = vWordOf w par`, and its lower-left point is `0`. The four strings
of Definition 1 anchored at `0` (`anchoredStrings`) place exactly the marked sites of
`SiteStrings.markedSites` (`placed_iff_marked_std`): the forward horizontal and reversed vertical
strings directly, the reversed horizontal and forward vertical strings by the half-turn identities
`ReflectedCoverConverse.hRev_halfTurn_odd`, `_even`, `vFwd_halfTurn_odd`, `_even`. The four-string
predicate of every standard tile (`MarksIn.standard_fourStrings_unconditional`) then gives both
clauses of Definition 1. The offsets (i) and (ii) are the corner anchors
`StdCornerAnchors.stdAnchorX_odd`, `stdAnchorY_odd` and their even forms. -/

namespace FLatticePaper.Tiles.StandardPseudoSquareAnchored

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.Standard (oddTile evenTile standard_tiles_normalised)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

/-- A point lies on the half-turn image of a list when its half-turn lies on the list. -/
theorem mem_map_halfTurn (T : Finset (ℤ × ℤ)) (L : List (ℤ × ℤ)) (x : ℤ × ℤ) :
    x ∈ L.map (halfTurn T) ↔ halfTurnCentre T - x ∈ L := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have e : halfTurnCentre T - halfTurn T y = y := by
      unfold halfTurn
      ext <;> simp
    rw [e]
    exact hy
  · intro hx
    refine List.mem_map.2 ⟨_, hx, ?_⟩
    unfold halfTurn
    ext <;> simp

/-- The points placed by the four anchored strings. -/
theorem mem_placedSites_anchored (wh wv : BinaryWord) (c x : GInt) :
    x ∈ placedSites (anchoredStrings wh wv c) ↔
      x ∈ placedSites (hStringAt wh c) ∨
        x ∈ placedSites (hRevStringAt wh.reverse (lastPosOf (vRevStringAt wv.reverse c))) ∨
        x ∈ placedSites (vRevStringAt wv.reverse c) ∨
        x ∈ placedSites (vStringAt wv (lastPosOf (hStringAt wh c))) := by
  simp only [anchoredStrings, placedSites, List.flatMap_append, List.mem_append, or_assoc]

/-- For a tile with lower-left point `0` whose reversed horizontal and forward vertical strings are
the half-turns of the forward horizontal and reversed vertical strings, the four anchored strings
place exactly the marked sites. -/
theorem placed_iff_marked (T : Finset (ℤ × ℤ)) (wh wv : BinaryWord) (hlow : lowLeft T = (0, 0))
    (hH : ∀ x,
      x ∈ placedSites (hRevStringAt wh.reverse (lastPosOf (vRevStringAt wv.reverse (0, 0)))) ↔
        halfTurnCentre T - x ∈ placedSites (hStringAt wh (0, 0)))
    (hV : ∀ x, x ∈ placedSites (vStringAt wv (lastPosOf (hStringAt wh (0, 0)))) ↔
      halfTurnCentre T - x ∈ placedSites (vRevStringAt wv.reverse (0, 0))) (x : GInt) :
    x ∈ placedSites (anchoredStrings wh wv (0, 0)) ↔ x ∈ markedSites T wh wv := by
  have eSh : ∀ y : GInt,
      y ∈ (stringSites false false wh).map (fun z => (z.1 + (0 : ℤ), z.2 + (0 : ℤ))) ↔
        y ∈ placedSites (hStringAt wh (0, 0)) := by
    intro y
    rw [StdPseudoAnchoredSets.placed_hStringAt_iff]
    simp
  have eSv : ∀ y : GInt,
      y ∈ (stringSites true true wv.reverse).map (fun z => (z.1 + (0 : ℤ) - 1, z.2 + (0 : ℤ) - 1)) ↔
        y ∈ placedSites (vRevStringAt wv.reverse (0, 0)) := by
    intro y
    rw [StdPseudoAnchoredSets.placed_vRevStringAt_iff]
    rfl
  rw [mem_placedSites_anchored]
  unfold markedSites
  simp only [hlow, List.mem_append, mem_map_halfTurn, eSh, eSv, hH, hV]
  tauto

/-- The four anchored strings of the standard tile of `w` place exactly its marked sites. -/
theorem placed_iff_marked_std (w : Word) (par : Bool) (x : GInt) :
    x ∈ placedSites (anchoredStrings (hWordOf w par) (vWordOf w par) 0) ↔
      x ∈ markedSites (tileOf w par) (hWordOf w par) (vWordOf w par) := by
  cases par
  · exact placed_iff_marked (oddTile w) _ _ (SiteLowLeft.lowLeft_oddTile w)
      (ReflectedCoverConverse.hRev_halfTurn_odd w) (ReflectedCoverConverse.vFwd_halfTurn_odd w) x
  · exact placed_iff_marked (evenTile w) _ _ (SiteLowLeft.lowLeft_evenTile w)
      (ReflectedCoverConverse.hRev_halfTurn_even w) (ReflectedCoverConverse.vFwd_halfTurn_even w) x

/-- A unit neighbour is one of the four listed neighbours. -/
theorem mem_unitNeighbours_of_unitApart {x y : GInt} (h : unitApart x y) :
    y ∈ unitNeighbours x := by
  unfold unitApart at h
  have ha := Int.natAbs_eq (x.1 - y.1)
  have hb := Int.natAbs_eq (x.2 - y.2)
  simp only [unitNeighbours, List.mem_cons, Prod.ext_iff, List.mem_nil_iff, or_false]
  omega

/-- The lower-left point of every standard tile is `0`. -/
theorem isLowerLeftPt_tileOf (w : Word) (par : Bool) :
    IsLowerLeftPt (↑(tileOf w par) : Set GInt) 0 := by
  cases par
  · exact (standard_tiles_normalised w).1
  · exact (standard_tiles_normalised w).2

/-- The four anchored strings of every standard tile lie in the tile. -/
theorem insideTile_tileOf (w : Word) (par : Bool) :
    InsideTile (↑(tileOf w par) : Set GInt) (anchoredStrings (hWordOf w par) (vWordOf w par) 0) :=
  fun x hx =>
    (MarksIn.standard_fourStrings_unconditional w par).1 x ((placed_iff_marked_std w par x).1 hx)

/-- The four anchored strings of every standard tile cover its inner boundary `∂⁻T`. -/
theorem innerBoundary_tileOf (w : Word) (par : Bool) :
    innerBoundaryPt (↑(tileOf w par) : Set GInt) ⊆
      placedSet (anchoredStrings (hWordOf w par) (vWordOf w par) 0) := by
  rintro x ⟨hxT, y, hy, hxy⟩
  exact (placed_iff_marked_std w par x).2
    ((MarksIn.standard_fourStrings_unconditional w par).2 x hxT
      ⟨hxT, y, mem_unitNeighbours_of_unitApart hxy, hy⟩)

/-- **Definition 1 for the standard tiles**: the standard tile of each child of every word `w` is a
`(w_h, w_v)`-pseudo-square, with `w_h = hWordOf w par` and `w_v = vWordOf w par`. -/
theorem isPseudoSquareAnchoredPt_tileOf (w : Word) (par : Bool) :
    IsPseudoSquareAnchoredPt (↑(tileOf w par) : Set GInt) (hWordOf w par) (vWordOf w par) :=
  ⟨0, isLowerLeftPt_tileOf w par, insideTile_tileOf w par, innerBoundary_tileOf w par⟩

/-- **Lemma 7.2 (b), odd child.** The standard tile `T(n/d)` of the odd child `n/d = fracOdd w` of
`w` is a `(w_h(n/d), w_v(n/d))`-pseudo-square, and at its lower-left point `c(T(n/d))`: (i) the last
tile `T` of `w_h(n/d)` has `c(T) - c(T(n/d)) = v_{n/d,1} - (1 + i)`; (ii) the last tile `T'` of
`rev(w_v(n/d))` has `c(T') - c(T(n/d)) = v_{n/d,2} - (2i - 1)`. -/
theorem standard_tile_pseudoSquare_odd (w : Word) :
    IsPseudoSquareAnchoredPt (↑(oddTile w) : Set GInt) (hWordOf w false) (vWordOf w false) ∧
      ∀ c : GInt, IsLowerLeftPt (↑(oddTile w) : Set GInt) c →
        lastPosOf (hStringAt (hWordOf w false) c) - c = texV1Odd (fracOdd w) - (1, 1) ∧
          lastPosOf (vRevStringAt (vWordOf w false).reverse c) - c =
            texV2 (fracOdd w) - (-1, 2) := by
  refine ⟨isPseudoSquareAnchoredPt_tileOf w false, fun c hc => ?_⟩
  have e : c = 0 := hc.unique (isLowerLeftPt_tileOf w false)
  subst e
  refine ⟨?_, ?_⟩
  · rw [sub_zero]
    exact StdCornerAnchors.stdAnchorX_odd w
  · rw [sub_zero, StdCornerAnchors.stdAnchorY_odd w]
    ext <;> simp
    ring

/-- **Lemma 7.2 (b), even child.** The same for the standard tile of the even child
`n/d = fracEven w`. -/
theorem standard_tile_pseudoSquare_even (w : Word) :
    IsPseudoSquareAnchoredPt (↑(evenTile w) : Set GInt) (hWordOf w true) (vWordOf w true) ∧
      ∀ c : GInt, IsLowerLeftPt (↑(evenTile w) : Set GInt) c →
        lastPosOf (hStringAt (hWordOf w true) c) - c = texV1Even (fracEven w) - (1, 1) ∧
          lastPosOf (vRevStringAt (vWordOf w true).reverse c) - c =
            texV2 (fracEven w) - (-1, 2) := by
  refine ⟨isPseudoSquareAnchoredPt_tileOf w true, fun c hc => ?_⟩
  have e : c = 0 := hc.unique (isLowerLeftPt_tileOf w true)
  subst e
  refine ⟨?_, ?_⟩
  · rw [sub_zero]
    exact StdCornerAnchors.stdAnchorX_even w
  · rw [sub_zero, StdCornerAnchors.stdAnchorY_even w]
    ext <;> simp
    ring

end FLatticePaper.Tiles.StandardPseudoSquareAnchored
