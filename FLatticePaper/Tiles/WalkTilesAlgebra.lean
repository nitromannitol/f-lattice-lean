import FLatticePaper.Tiles.PseudoSquare
import FLatticePaper.Tiles.AlmostTiling
import FLatticePaper.Tiles.BoundaryStrings

/-! # The walk of the boundary word of a horizontal word, tile by tile (algebra of the bridge)

This is the list-level part of the bridge between boundary walks and stacked cells: the tile of a letter given the previous
letter (`tl`), the offset `dl` of a tile's walk start, the pair sequence `pairsL` (which equals the pairs of `tileSeq` by
`pairs_eq`), and the three facts about one `gPair` step used in the induction: its endpoint, and that its vertices are the
start, the point `(1,0)`, and the endpoint. -/

namespace FLatticePaper.Tiles.WalkTilesAlgebra

open FLatticePaper.Tiles

/-- The tile of a letter given the letter before it (the rule of `tileSeqAux`). -/
def tl : Option Letter → Letter → ZTile
  | _, .p => ZTile.zero
  | some .q, .q => ZTile.oneD
  | _, .q => ZTile.one

/-- The offset of the walk start of a tile: zero for `zero` and `one`, `(1,-1)` for `oneD`. -/
def dl : ZTile → GInt
  | .zero => (0, 0)
  | .one => (0, 0)
  | .oneD => (1, -1)

/-- The pair sequence of a word, read with the letter before it. -/
def pairsL : Option Letter → BinaryWord → F2Word
  | _, [] => []
  | _, [_] => []
  | prev, x :: y :: L => gPair (tl prev x) (tl (some x) y) ++ pairsL (some x) (y :: L)

theorem tileSeqAux_cons (prev : Option Letter) (x : Letter) (L : BinaryWord) :
    tileSeqAux prev (x :: L) = tl prev x :: tileSeqAux (some x) L := by
  cases x <;> rcases prev with _ | (_ | _) <;> rfl

theorem walk_nil (c : GInt) : F2Word.walk c [] = [c] := rfl

theorem walk_cons (c : GInt) (a : Unit4) (w : F2Word) :
    F2Word.walk c (a :: w) = c :: F2Word.walk (c + a.vec) w := by
  simp [F2Word.walk]

theorem sum_cons (a : Unit4) (w : F2Word) : F2Word.sum (a :: w) = a.vec + F2Word.sum w := by
  simp [F2Word.sum]

theorem walk_head (c : GInt) (w : F2Word) : ∃ t, F2Word.walk c w = c :: t := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons a w => exact ⟨_, walk_cons c a w⟩

/-- The walk of a concatenation: the walk of the first part, then the walk of the second part from its endpoint. -/
theorem walk_append (c : GInt) (w1 w2 : F2Word) :
    F2Word.walk c (w1 ++ w2) = F2Word.walk c w1 ++ (F2Word.walk (c + F2Word.sum w1) w2).tail := by
  induction w1 generalizing c with
  | nil =>
    obtain ⟨t, ht⟩ := walk_head c w2
    simp only [List.nil_append, walk_nil, F2Word.sum, List.map_nil, List.sum_nil, add_zero, List.singleton_append]
    rw [ht]
    rfl
  | cons a w ih =>
    simp [walk_cons, sum_cons, ih, add_assoc]

/-- The sum of a concatenation. -/
theorem sum_append (w1 w2 : F2Word) : F2Word.sum (w1 ++ w2) = F2Word.sum w1 + F2Word.sum w2 := by
  simp [F2Word.sum, List.sum_append]

/-- The one-letter step of a horizontal walk, in the tile of the first letter of `gPair`. -/
theorem gPair_walk_mem (prev : Option Letter) (x y : Letter) :
    ∀ v ∈ F2Word.walk (dl (tl prev x)) (gPair (tl prev x) (tl (some x) y)),
      v = dl (tl prev x) ∨ v = (1, 0) ∨ v = zeroOneHorizontalStep y + dl (tl (some x) y) := by
  intro v hv
  rcases x with _ | _ <;> rcases y with _ | _ <;> rcases prev with _ | (_ | _) <;>
    simp [tl, dl, gPair, F2Word.walk, zeroOneHorizontalStep, Unit4.vec] at hv ⊢ <;> tauto

/-- The endpoint of one `gPair` step: the start tile offset plus the sum of the pair is the next tile offset. -/
theorem gPair_endpoint (prev : Option Letter) (x y : Letter) :
    dl (tl prev x) + F2Word.sum (gPair (tl prev x) (tl (some x) y)) =
      zeroOneHorizontalStep y + dl (tl (some x) y) := by
  rcases x with _ | _ <;> rcases y with _ | _ <;> rcases prev with _ | (_ | _) <;>
    simp [tl, dl, gPair, F2Word.sum, zeroOneHorizontalStep, Unit4.vec]

/-- The pair sequence is the pair sequence of `tileSeqAux`. -/
theorem pairs_eq (L : BinaryWord) (prev : Option Letter) :
    ((tileSeqAux prev L).zip (tileSeqAux prev L).tail).flatMap (fun ab => gPair ab.1 ab.2) = pairsL prev L := by
  induction L generalizing prev with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L' =>
      rw [tileSeqAux_cons, tileSeqAux_cons, List.tail_cons, List.zip_cons_cons, List.flatMap_cons]
      have h := ih (some x)
      rw [tileSeqAux_cons] at h
      rw [List.tail_cons] at h
      simp only [pairsL]
      rw [← h]

/-- The boundary word of a horizontal word is its pair sequence followed by the final `1`. -/
theorem gH_eq (L : BinaryWord) : gH L = pairsL none L ++ [Unit4.one] := by
  unfold gH
  simp only [tileSeq]
  rw [pairs_eq]

end FLatticePaper.Tiles.WalkTilesAlgebra
