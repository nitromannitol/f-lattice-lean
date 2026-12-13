import FLatticePaper.Tiles.MixedCompatEdges
import FLatticePaper.Tiles.H3Data
import FLatticePaper.Tiles.VerticalRight

namespace FLatticePaper.Tiles.Terra1MixedEdgePaths

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardBoundary SiteStrings SiteInduction MixedCompatEdges

/-- Exact placed canonical path corresponding to a mixed-compatibility side. -/
def canonicalPath (a : GInt) (b r : F2Word) : Side → List GInt
  | .hPlus => F2Word.walk a b
  | .vPlus => F2Word.walk (a + F2Word.sum b) r
  | .hMinus => F2Word.walk (a + F2Word.sum b + F2Word.sum r) (b.map Unit4.neg)
  | .vMinus => F2Word.walk (a + F2Word.sum r) (r.map Unit4.neg)

/-- Generic predicate normalization for a horizontal word and its rotated partner. -/
theorem edge_iff_canonical (w wr : BinaryWord) (b r : F2Word) (X Y a z : GInt)
    (hb : b = gH w) (hr : r = (gH wr).map Unit4.mulI)
    (hx : X - (0,1) = F2Word.sum b)
    (hc : X + Y + (1,-1) = F2Word.sum b + F2Word.sum r) (s : Side) :
    edge w wr X Y s (z-a) ↔ z ∈ canonicalPath a b r s := by
  cases s with
  | hPlus =>
    change z-a ∈ F2Word.walk 0 (gH w) ↔ z ∈ F2Word.walk a b
    rw [hb, WalkDecomp.walk_translate a (gH w), List.mem_map]
    constructor
    · intro h
      exact ⟨z-a, h, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [add_sub_cancel_left] using hy
  | hMinus =>
    change X + Y + (1,-1) - (z-a) ∈ F2Word.walk 0 (gH w) ↔
      z ∈ F2Word.walk (a + F2Word.sum b + F2Word.sum r) (b.map Unit4.neg)
    rw [hc, hb, WalkDecomp.walk_neg, List.mem_map]
    constructor
    · intro h
      exact ⟨F2Word.sum (gH w) + F2Word.sum r - (z-a), h, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      have h : F2Word.sum (gH w) + F2Word.sum r - (a + F2Word.sum (gH w) + F2Word.sum r - y - a) = y := by abel
      rwa [h]
  | vPlus =>
    change (∃ y, y ∈ F2Word.walk 0 (gH wr) ∧ z-a = mulI y + (X-(0,1))) ↔
      z ∈ F2Word.walk (a + F2Word.sum b) r
    rw [hx, hr, VerticalRight.walk_map_mulI_shift, List.mem_map]
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change a + F2Word.sum b + mulI y = z
      calc
        a + F2Word.sum b + mulI y = a + (mulI y + F2Word.sum b) := by abel
        _ = a + (z-a) := congrArg (fun t : GInt => a+t) he.symm
        _ = z := by abel
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change a + F2Word.sum b + mulI y = z at he
      rw [← he]
      abel
  | vMinus =>
    change (∃ y, y ∈ F2Word.walk 0 (gH wr) ∧ X+Y+(1,-1)-(z-a) = mulI y + (X-(0,1))) ↔
      z ∈ F2Word.walk (a + F2Word.sum r) (r.map Unit4.neg)
    rw [hc, hx, WalkDecomp.walk_neg, hr, VerticalRight.walk_zero_map_mulI, List.map_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change a + F2Word.sum ((gH wr).map Unit4.mulI) - mulI y = z
      have hm : mulI y = F2Word.sum ((gH wr).map Unit4.mulI) - (z-a) := by
        calc
          mulI y = (mulI y + F2Word.sum b) - F2Word.sum b := by abel
          _ = (F2Word.sum b + F2Word.sum ((gH wr).map Unit4.mulI) - (z-a)) - F2Word.sum b := by rw [he]
          _ = F2Word.sum ((gH wr).map Unit4.mulI) - (z-a) := by abel
      rw [hm]
      abel
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change a + F2Word.sum ((gH wr).map Unit4.mulI) - mulI y = z at he
      rw [← he]
      abel

/-- The actual odd parent's edge predicate at arbitrary placement. -/
theorem odd_edge_iff (u : Word) (a z : GInt) (s : Side) :
    edge (hWordOf u false) (hWordOf (swapW u) true)
      (texV1Odd (curO u)) (texV2 (curO u)) s (z-a) ↔
    z ∈ canonicalPath a (oddBottom u) (oddRight u) s := by
  apply edge_iff_canonical
  · simpa [oddBottom, hWordOf] using RegisterLink.oddBottom_eq_gH u
  · simpa [oddRight, swapW, hWordOf] using
      congrArg (fun x => x.map Unit4.mulI) (RegisterLink.evenBottom_eq_gH (swapW u))
  · rw [H3Data.sum_oddBottom_eq]
    simp [texV1Odd]
  · rw [H3Data.sum_oddBottom_eq, H3Data.sum_oddRight_eq]
    simp [texV1Odd, texV2, Prod.ext_iff]; omega

/-- The actual even parent's edge predicate at arbitrary placement. -/
theorem even_edge_iff (u : Word) (a z : GInt) (s : Side) :
    edge (hWordOf u true) (hWordOf (swapW u) false)
      (texV1Even (curE u)) (texV2 (curE u)) s (z-a) ↔
    z ∈ canonicalPath a (evenBottom u) (evenRight u) s := by
  apply edge_iff_canonical
  · simpa [evenBottom, hWordOf] using RegisterLink.evenBottom_eq_gH u
  · simpa [evenRight, swapW, hWordOf] using
      congrArg (fun x => x.map Unit4.mulI) (RegisterLink.oddBottom_eq_gH (swapW u))
  · rw [H3Data.sum_evenBottom_eq]
    simp [texV1Even]
  · rw [H3Data.sum_evenBottom_eq, H3Data.sum_evenRight_eq]
    simp [texV1Even, texV2, Prod.ext_iff]; omega

#print axioms edge_iff_canonical
#print axioms odd_edge_iff
#print axioms even_edge_iff

end FLatticePaper.Tiles.Terra1MixedEdgePaths
