import FLatticePaper.Tiles.LTransport

/-! # Translating a family of pieces keeps its agreement constants

For the odd L-corrections of `3^P 2^k`, passing from `k` to `k+1` translates every old piece by the same `t` and changes the
affine factor by the same `da` (the stems, the bridge and the heads all move with `k`). Translation by `(t, da)` preserves the
agreement of a family of pieces, with the same constants, since `pieceVal (mvx t da p) x = pieceVal p (x - t) + dotS da x`. -/

namespace FLatticePaper.Tiles.OddLevelTransport

open FLatticePaper.Tiles FLatticePaper.Tiles.LTransport FLatticePaper.Tiles.JointGlue FLatticePaper.Tiles.JointFamily

theorem pieceVal_mvx (t da : Site) (p : Piece) (x : Site) :
    pieceVal (mvx t da p) x = pieceVal p (x - t) + dotS da x + dotS p.aff t := by
  have e : x - (p.off + t) = x - t - p.off := by abel
  simp only [pieceVal, mvx, e, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Translating a family of pieces by `(t, da)` (the same for all pieces) keeps agreement, with constants
shifted by the piece's own `dotS p.aff t`. -/
theorem piecesAgree_map_mvx (ps : List Piece) (κ : ℕ → ℤ) (t da : Site) (h : PiecesAgree ps κ) :
    ∃ κ' : ℕ → ℤ, PiecesAgree (ps.map (mvx t da)) κ' := by
  refine ⟨fun i => κ i - (match ps[i]? with | some p => dotS p.aff t | none => 0), ?_⟩
  intro i j p q hp hq x hxp hxq hxe hxf
  rcases hpi : ps[i]? with _ | p0
  · simp [List.getElem?_map, hpi] at hp
  rcases hqj : ps[j]? with _ | q0
  · simp [List.getElem?_map, hqj] at hq
  simp only [List.getElem?_map, hpi, Option.map_some, Option.some.injEq] at hp
  simp only [List.getElem?_map, hqj, Option.map_some, Option.some.injEq] at hq
  subst hp hq
  rw [pieceVal_mvx, pieceVal_mvx]
  have key := h i j p0 q0 hpi hqj (x - t) ((mem_placed_mvx p0 t da x).1 hxp)
    ((mem_placed_mvx q0 t da x).1 hxq) (fun h' => hxe ((mem_exc_mvx p0 t da x).2 h'))
    (fun h' => hxf ((mem_exc_mvx q0 t da x).2 h'))
  simp only [hpi, hqj]
  linarith

end FLatticePaper.Tiles.OddLevelTransport
