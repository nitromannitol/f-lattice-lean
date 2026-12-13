import FLatticePaper.Tiles.StdPseudoAnchoredSets

/-! Contact geometry for expanded marked alternate copies. -/

namespace FLatticePaper.Tiles.WeakAltExpandedContact

open FLatticePaper.Farey FLatticePaper.Construction
open SiteStrings

/-- The two letters repeated in the horizontal word of each rotated register. -/
def qp : BinaryWord := [.q, .p]

/-- A `qp` block after a preceding `p` advances its cursor by `(3,1)`. -/
theorem qp_origins (m : ℕ) (tail : BinaryWord) (a b : ℤ)
    (o : Site × Letter × Bool)
    (ho : o ∈ origins false false (some .p) (a, b) ((List.replicate m qp).flatten ++ tail)) :
    (∃ j : ℕ, j < m ∧
      (o = ((a + 3 * (j : ℤ) + 1, b + (j : ℤ) + 1), .q, false) ∨
       o = ((a + 3 * (j : ℤ) + 3, b + (j : ℤ) + 1), .p, false))) ∨
    o ∈ origins false false (some .p) (a + 3 * (m : ℤ), b + (m : ℤ)) tail := by
  induction m generalizing a b with
  | zero => exact Or.inr (by simpa using ho)
  | succ m ih =>
    have hstep :
        origins false false (some .p) (a, b) (qp ++ (List.replicate m qp).flatten ++ tail) =
          ((a+1,b+1), .q, false) ::
          ((a+3,b+1), .p, false) ::
          origins false false (some .p) (a+3,b+1) ((List.replicate m qp).flatten ++ tail) := by
      simp [qp, origins, dxdy, add_assoc]
    rw [List.replicate_succ, List.flatten_cons, hstep] at ho
    simp only [List.mem_cons] at ho
    rcases ho with hq | hp | hrest
    · exact Or.inl ⟨0, by omega, Or.inl (by simpa using hq)⟩
    · exact Or.inl ⟨0, by omega, Or.inr (by simpa using hp)⟩
    · rcases ih (a+3) (b+1) hrest with ⟨j,hj,hq|hp⟩ | htail
      · left
        refine ⟨j+1, by omega, Or.inl ?_⟩
        rw [hq]
        congr 2 <;> push_cast <;> ring
      · left
        refine ⟨j+1, by omega, Or.inr ?_⟩
        rw [hp]
        congr 2 <;> push_cast <;> ring
      · right
        have hpos : (a + 3 + 3 * (m : ℤ), b + 1 + (m : ℤ)) =
            (a + 3 * ((m+1 : ℕ) : ℤ), b + ((m+1 : ℕ) : ℤ)) := by
          push_cast
          ext <;> simp <;> ring
        rw [← hpos]
        exact htail

/-- The least `x - 3y` marks on the even-first rotated register. -/
theorem even_first_marks (m : ℕ) (hm : 1 ≤ m) (z : Site)
    (hz : z ∈ placedSites (hStringAt ((List.replicate m qp).flatten ++ [.p]) 0)) :
    -4 ≤ z.1 - 3 * z.2 ∧
      (z.1 - 3 * z.2 = -4 → ∃ j : ℕ, j < m ∧ z = (3 * (j : ℤ) + 2, (j : ℤ) + 2)) := by
  have hsites := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  clear hz
  unfold stringSites startPos at hsites
  simp only [Bool.false_eq_true, if_false] at hsites
  have hstart : origins false false none (0, 0) ((List.replicate m qp).flatten ++ [.p]) =
      origins false false (some .p) (-1, -1) ((List.replicate m qp).flatten ++ [.p]) := by
    cases m with
    | zero => omega
    | succ m => simp [List.replicate_succ, qp, origins, dxdy]
  rw [hstart] at hsites
  obtain ⟨o, ho, hmap⟩ := List.mem_flatMap.1 hsites
  clear hsites
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmap
  rcases qp_origins m [.p] (-1) (-1) o ho with ⟨j,hj,hq|hp⟩ | ht
  · rw [hq] at hb ⊢
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [hp] at hb ⊢
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by (simp; omega), fun h => ?_⟩ <;>
      first | (simp at h; omega) | exact ⟨j, hj, by
        ext <;> simp
        all_goals ring⟩
  · simp only [origins, dxdy, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [ht] at hb ⊢
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- The least `x - 3y` marks on the odd-first rotated register. -/
theorem odd_first_marks (m : ℕ) (z : Site)
    (hz : z ∈ placedSites (hStringAt ([.q, .q, .p] ++ (List.replicate m qp).flatten) 0)) :
    -6 ≤ z.1 - 3 * z.2 ∧
      (z.1 - 3 * z.2 = -6 → ∃ j : ℕ, j ≤ m + 1 ∧ z = (3 * (j : ℤ), (j : ℤ) + 2)) := by
  have hsites := (StdPseudoAnchoredSets.placed_hStringAt_iff _ z).1 hz
  clear hz
  unfold stringSites startPos at hsites
  simp only [Bool.false_eq_true, if_false] at hsites
  simp only [List.cons_append, List.nil_append, origins, dxdy, Bool.false_eq_true,
    if_false, if_true, reduceCtorEq, List.flatMap_cons, List.mem_append,
    List.mem_flatMap, List.mem_map] at hsites
  rcases hsites with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨o,ho,b,hb,rfl⟩
  · simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp
  · simp only [Bool.not_false, Bool.true_and, beq_self_eq_true, baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, fun h => ?_⟩ <;>
      first | omega | exact ⟨0, by omega, by norm_num⟩
  · simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, fun h => ?_⟩ <;>
      first | omega | exact ⟨1, by omega, by norm_num⟩
  · have htail := qp_origins m [] 3 1 o (by simpa using ho)
    rcases htail with ⟨j,hj,hq|hp⟩ | he
    · rw [hq] at hb ⊢
      simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp <;> omega
    · rw [hp] at hb ⊢
      simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by (simp; omega), fun h => ?_⟩ <;>
        first | (simp at h; omega) | exact ⟨j + 2, by omega, by push_cast; ext <;> simp <;> ring⟩
    · simp [origins] at he


/-- The fixed register word and the horizontal child word for an initial
three followed by any number of twos. -/
theorem three_twos_words (r : ℕ) :
    (quadAt [] (Digit.three :: List.replicate r Digit.two)).parentQ = qp ∧
    hWordOf (Digit.three :: List.replicate r Digit.two) false =
      (List.replicate (2 * (r + 1)) qp).flatten ++ [.p] := by
  induction r with
  | zero => simp [hWordOf, quadAt, initialQuad, WordQuad.step, childWords, qp]
  | succ r ih =>
    have hw : Digit.three :: List.replicate (r + 1) Digit.two =
        (Digit.three :: List.replicate r Digit.two) ++ [Digit.two] := by
      simp [List.replicate_succ']
    have hc : ((Digit.three :: List.replicate r Digit.two) ++ [Digit.two]).count Digit.one = 0 := by
      simp [List.count_replicate]
    change (quadAt [] (Digit.three :: List.replicate r Digit.two)).parentQ = qp ∧
      (quadAt [] (Digit.three :: List.replicate r Digit.two)).childP =
        (List.replicate (2 * (r + 1)) qp).flatten ++ [.p] at ih
    have hrepl : 2 * (r + 1 + 1) = 2 + 2 * (r + 1) := by omega
    simp only [hWordOf, Bool.false_eq_true, if_false]
    rw [hw, quadAt_append_singleton]
    simp [WordQuad.step, childWords, List.count_replicate, ih.1, ih.2, hrepl, List.replicate_add,
      List.append_assoc]

/-- The fixed register word and the horizontal child word for an initial
one followed by any number of twos. -/
theorem one_twos_words (r : ℕ) :
    (quadAt [] (Digit.one :: List.replicate r Digit.two)).parentQ = qp ∧
    hWordOf (Digit.one :: List.replicate r Digit.two) false =
      [.q, .q, .p] ++ (List.replicate (2 * (r + 1)) qp).flatten := by
  induction r with
  | zero => simp [hWordOf, quadAt, initialQuad, WordQuad.step, childWords, qp]
  | succ r ih =>
    have hw : Digit.one :: List.replicate (r + 1) Digit.two =
        (Digit.one :: List.replicate r Digit.two) ++ [Digit.two] := by
      simp [List.replicate_succ']
    have hc : ((Digit.one :: List.replicate r Digit.two) ++ [Digit.two]).count Digit.one = 1 := by
      simp [List.count_replicate]
    change (quadAt [] (Digit.one :: List.replicate r Digit.two)).parentQ = qp ∧
      (quadAt [] (Digit.one :: List.replicate r Digit.two)).childP =
        [.q, .q, .p] ++ (List.replicate (2 * (r + 1)) qp).flatten at ih
    have hrepl : 2 * (r + 1 + 1) = 2 * (r + 1) + 2 := by omega
    simp only [hWordOf, Bool.false_eq_true, if_false]
    rw [hw, quadAt_append_singleton]
    simp [WordQuad.step, childWords, List.count_replicate, ih.1, ih.2, hrepl, List.replicate_add,
      List.flatten_append, List.append_assoc]


/-- The two even-first rotated marks in an expanded contact force a
position in the physical run based at `(0,9)`. -/
theorem even_first_contact_run (m : ℕ) (hm : 1 ≤ m) (n : ℤ) (hn : n = (m : ℤ) + 1)
    (x y : Site)
    (hx : x ∈ placedSites (hStringAt ((List.replicate m qp).flatten ++ [.p]) 0))
    (hy : y ∈ placedSites (hStringAt ((List.replicate m qp).flatten ++ [.p]) 0))
    (hs : x + y = (3 * n - 8, n)) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ n - 4 ∧
      (2 - n + x.2, 3 * n - 1 - x.1) = (-j, 9 + 3 * j) := by
  have hn' : n = (m : ℤ) + 1 := hn
  clear hn
  obtain ⟨hxg, hxC⟩ := even_first_marks m hm x hx
  obtain ⟨hyg, hyC⟩ := even_first_marks m hm y hy
  have hsx := congrArg Prod.fst hs
  have hsy := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hsx hsy
  obtain ⟨i, hi, hx'⟩ := hxC (by omega)
  obtain ⟨i', hi', hy'⟩ := hyC (by omega)
  rw [hx', hy'] at hsy
  dsimp at hsy
  refine ⟨n - 4 - (i : ℤ), by omega, by omega, ?_⟩
  rw [hx']
  ext <;> simp <;> omega

/-- The two odd-first rotated marks in an expanded contact force a
position in the physical run based at `(d,n+7)`. -/
theorem odd_first_contact_run (m : ℕ) (n d : ℤ) (hn : n = (m : ℤ) + 1)
    (x y : Site)
    (hx : x ∈ placedSites (hStringAt ([.q,.q,.p] ++ (List.replicate m qp).flatten) 0))
    (hy : y ∈ placedSites (hStringAt ([.q,.q,.p] ++ (List.replicate m qp).flatten) 0))
    (hs : x + y = (3 * n + 6, n + 6)) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ n - 2 ∧
      (d + 4 - x.2, n + 1 + x.1) = (d - j, n + 7 + 3 * j) := by
  obtain ⟨hxg, hxC⟩ := odd_first_marks m x hx
  obtain ⟨hyg, hyC⟩ := odd_first_marks m y hy
  have hsx := congrArg Prod.fst hs
  have hsy := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hsx hsy
  obtain ⟨i, hi, hx'⟩ := hxC (by omega)
  obtain ⟨i', hi', hy'⟩ := hyC (by omega)
  rw [hx', hy'] at hsy
  dsimp at hsy
  refine ⟨(i : ℤ) - 2, by omega, by omega, ?_⟩
  rw [hx']
  ext <;> simp <;> omega

end FLatticePaper.Tiles.WeakAltExpandedContact
