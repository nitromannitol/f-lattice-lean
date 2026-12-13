import FLatticePaper.Tiles.WalkRows

/-! # Unit contacts on forward horizontal boundary walks -/

namespace FLatticePaper.Tiles.MonotoneSharedEdge

private theorem rank_at (c : GInt) (w : F2Word)
    (h : ∀ s ∈ w, s = .one ∨ s = .i) (i : ℕ) (hi : i < (F2Word.walk c w).length) :
    (F2Word.walk c w)[i].1 + (F2Word.walk c w)[i].2 = c.1 + c.2 + i := by
  induction w generalizing c i with
  | nil =>
    have : i = 0 := by simpa [F2Word.walk] using hi
    subst i
    simp [F2Word.walk]
  | cons s w ih =>
    have hs : s = .one ∨ s = .i := h s List.mem_cons_self
    have hrest : ∀ t ∈ w, t = .one ∨ t = .i :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hvec : s.vec.1 + s.vec.2 = 1 := by
      rcases hs with rfl | rfl <;> decide
    cases i with
    | zero => simp [walkCons]
    | succ i =>
      have hi' : i < (F2Word.walk (c + s.vec) w).length := by
        simpa [walkCons] using hi
      simp only [walkCons, List.getElem_cons_succ, Nat.cast_succ]
      rw [ih (c + s.vec) hrest i hi']
      simp only [Prod.fst_add, Prod.snd_add]
      omega

/-- Two vertices of a forward horizontal walk that differ by a positive unit
step are joined by that directed edge in the walk. -/
theorem of_positive_step (c : GInt) (w : F2Word)
    (h : ∀ s ∈ w, s = .one ∨ s = .i) {x y : GInt}
    (hx : x ∈ F2Word.walk c w) (hy : y ∈ F2Word.walk c w)
    (he : y = x + gOne ∨ y = x + gI) : (x, y) ∈ edgesFrom c w := by
  let walk := F2Word.walk c w
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  have hrx := rank_at c w h i hi
  have hry := rank_at c w h j hj
  rw [hix] at hrx
  rw [hjy] at hry
  have he' : y.1 + y.2 = x.1 + x.2 + 1 := by
    rcases he with rfl | rfl <;> simp [gOne, gI] <;> omega
  have hij : j = i + 1 := by omega
  subst j
  have hit : i < walk.tail.length := by
    rw [List.length_tail]
    change i + 1 < walk.length at hj
    omega
  rw [← zip_walk_eq]
  change (x, y) ∈ walk.zip walk.tail
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hi, hit⟩, ?_⟩
  rw [List.getElem_zip, List.getElem_tail]
  exact Prod.ext hix hjy

end FLatticePaper.Tiles.MonotoneSharedEdge
