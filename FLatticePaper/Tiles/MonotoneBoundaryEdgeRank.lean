import FLatticePaper.Tiles.WalkRows

/-! Strict ranks of the starting vertices of monotone edge walks. -/

namespace FLatticePaper.Tiles.MonotoneBoundaryEdgeRank

/-- The starting vertex rank of edge i rises by exactly its index. -/
theorem edgeStartRankAt (rank : GInt → ℤ) (w : F2Word)
    (hstep : ∀ s ∈ w, ∀ p : GInt, rank (p + s.vec) = rank p + 1)
    (c : GInt) (i : ℕ) (hi : i < (edgesFrom c w).length) :
    rank ((edgesFrom c w)[i].1) = rank c + i := by
  induction w generalizing c i with
  | nil => simp [edgesFrom] at hi
  | cons s w ih =>
    have hs : ∀ p : GInt, rank (p + s.vec) = rank p + 1 :=
      hstep s List.mem_cons_self
    have hrest : ∀ t ∈ w, ∀ p : GInt, rank (p + t.vec) = rank p + 1 :=
      fun t ht => hstep t (List.mem_cons_of_mem _ ht)
    cases i with
    | zero => simp [edgesFrom]
    | succ i =>
      have hi' : i < (edgesFrom (c + s.vec) w).length := by
        simpa [edgesFrom] using hi
      simp only [edgesFrom, List.getElem_cons_succ, Nat.cast_succ]
      rw [ih hrest (c + s.vec) i hi', hs c]
      omega

/-- A unit rise at every letter makes starting-vertex ranks strictly pairwise ordered. -/
theorem edgesFrom_startRankPairwise (rank : GInt → ℤ) (w : F2Word)
    (hstep : ∀ s ∈ w, ∀ p : GInt, rank (p + s.vec) = rank p + 1)
    (c : GInt) :
    (edgesFrom c w).Pairwise (fun e e' => rank e.1 < rank e'.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [edgeStartRankAt rank w hstep c i hi, edgeStartRankAt rank w hstep c j hj]
  omega

/-- The rank induced by the integer linear form with coefficients a and b. -/
def linearRank (a b : ℤ) (p : GInt) : ℤ := a * p.1 + b * p.2

/-- Linear ranks need only rise by one on the letters in the word. -/
theorem edgesFrom_linearRankPairwise (a b : ℤ) (w : F2Word)
    (hstep : ∀ s ∈ w, a * s.vec.1 + b * s.vec.2 = 1)
    (c : GInt) :
    (edgesFrom c w).Pairwise (fun e e' => linearRank a b e.1 < linearRank a b e'.1) := by
  apply edgesFrom_startRankPairwise
  intro s hs p
  have h := hstep s hs
  simp only [linearRank, Prod.fst_add, Prod.snd_add, mul_add]
  omega

end FLatticePaper.Tiles.MonotoneBoundaryEdgeRank
