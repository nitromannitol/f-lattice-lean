import FLatticePaper.Tiles.ThreeOneVerticalPhysicalJ0
import FLatticePaper.Tiles.StandardBaseWords

/-! Literal side-word structure for the three-edge vertical contact. -/

namespace FLatticePaper.Tiles.ThreeOneVerticalOrderedJ0

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle ThreeOneHorizontal
open BaseCellIdentities StandardBoundary StackedPaths BoundaryWalks ThreeOneVerticalPhysicalJ0

/-- Literal canonical right-side words of both parents. -/
theorem right_words (k : ℕ) :
    oddRight (run k) = [Unit4.i] ++ (List.replicate (2 * (k + 1)) [Unit4.i, Unit4.negOne]).flatten ++
      [Unit4.i, Unit4.i] ∧
    evenRight (run k) = [Unit4.i] ++ (List.replicate (2 * (k + 1) + 1) [Unit4.i, Unit4.negOne]).flatten ++
      [Unit4.i, Unit4.i] := by
  constructor
  · simp [oddRight, run, List.map_replicate, Digit.swapTwoThree, StandardBaseWords.bottomEdges_two,
      baseTwoEdges, oneI, List.map_flatten, List.map_replicate, Unit4.mulI]
  · simp [evenRight, run, List.map_replicate, Digit.swapTwoThree, StandardBaseWords.bottomEdges_two,
      baseTwoEdges, oneI, List.map_flatten, List.map_replicate, Unit4.mulI]

/-- The odd parent's bottom path begins with an eastward step. -/
theorem odd_bottom_head (k : ℕ) : ∃ w : F2Word, oddBottom (run k) = Unit4.one :: w := by
  unfold oddBottom run
  rw [StandardBaseWords.bottomEdges_three _ (by omega)]
  simp [baseThreeEdges, oneOne, List.replicate_succ, List.flatten_cons]

/-- The alternating north-west two-step word. -/
def zig (n : ℕ) : F2Word := (List.replicate n [Unit4.i, Unit4.negOne]).flatten

private theorem shift_zig (n : ℕ) :
    [Unit4.i] ++ (List.replicate n [Unit4.negOne, Unit4.i]).flatten = zig n ++ [Unit4.i] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    simpa only [zig, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] using congrArg (fun x : F2Word => Unit4.i :: Unit4.negOne :: x) ih

/-- The even parent's actual right-side word reads the same in reverse. -/
theorem even_right_reverse (k : ℕ) :
    (evenRight (run k)).reverse = [Unit4.i] ++ zig (2 * (k + 1) + 1) ++ [Unit4.i, Unit4.i] := by
  rw [(right_words k).2]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_flatten,
    List.map_replicate, List.reverse_replicate, List.nil_append, List.cons_append]
  have h := shift_zig (2 * (k + 1) + 1)
  simp only [List.cons_append, List.nil_append] at h ⊢
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using congrArg (fun x : F2Word => Unit4.i :: x ++ [Unit4.i]) h

/-- The total displacement of the alternating word. -/
theorem zig_sum (n : ℕ) : F2Word.sum (zig n) = (-(n : ℤ), (n : ℤ)) := by
  induction n with
  | zero => simp [zig, F2Word.sum, Prod.mk_zero_zero]
  | succ n ih =>
    have h : zig (n + 1) = [Unit4.i, Unit4.negOne] ++ zig n := by
      simp [zig, List.replicate_succ, List.flatten_cons]
    rw [h, F2Word_sum_append, ih]
    ext <;> simp [F2Word.sum, Unit4.vec, Nat.cast_succ]; ring

/-- A northward edge followed after any number of alternating steps by a north-west pair. -/
theorem zig_pattern (c : GInt) (n : ℕ) (tail : F2Word) :
    (edgesFrom c [Unit4.i] ++ edgesFrom (c + (0, 1) + (-(n : ℤ), (n : ℤ))) [Unit4.i, Unit4.negOne]).Sublist
      (edgesFrom c ([Unit4.i] ++ (zig n ++ ([Unit4.i, Unit4.negOne] ++ tail)))) := by
  have ht : c + F2Word.sum [Unit4.i] + F2Word.sum (zig n) = c + (0, 1) + (-(n : ℤ), (n : ℤ)) := by
    rw [zig_sum]
    simp [F2Word.sum, Unit4.vec]
  rw [edgesFrom_append, edgesFrom_append, ht, edgesFrom_append]
  have h : (edgesFrom (c + (0, 1) + (-(n : ℤ), (n : ℤ))) [Unit4.i, Unit4.negOne]).Sublist
      (edgesFrom (c + F2Word.sum [Unit4.i]) (zig n) ++
        (edgesFrom (c + (0, 1) + (-(n : ℤ), (n : ℤ))) [Unit4.i, Unit4.negOne] ++
          edgesFrom (c + (0, 1) + (-(n : ℤ), (n : ℤ)) + F2Word.sum [Unit4.i, Unit4.negOne]) tail)) := by
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact (List.Sublist.refl _).append h

/-- The literal three physical edges occur in order on Q[0]'s reverse right side. -/
theorem physical_even_side (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 0 0) ((evenRight (run k)).reverse)) := by
  let n : ℕ := 2 * (k + 1)
  have hz : zig (n + 1) = zig n ++ [Unit4.i, Unit4.negOne] := by
    simp [zig, List.replicate_succ', List.flatten_append]
  have hw : (evenRight (run k)).reverse =
      [Unit4.i] ++ (zig n ++ ([Unit4.i, Unit4.negOne] ++ [Unit4.i, Unit4.i])) := by
    rw [even_right_reverse]
    change [Unit4.i] ++ zig (n + 1) ++ [Unit4.i, Unit4.i] = _
    rw [hz]
    simp [List.append_assoc]
  rw [(actual_offsets k).2, hw]
  have h := zig_pattern (2 * denominator k, 2) n [Unit4.i, Unit4.i]
  have hn : (n : ℤ) = denominator k - 2 := by
    dsimp [n, denominator]
    ring
  have he : edgesFrom (2 * denominator k, 2) [Unit4.i] ++
      edgesFrom ((2 * denominator k, 2) + (0, 1) + (-(n : ℤ), (n : ℤ))) [Unit4.i, Unit4.negOne] = physicalList k := by
    rw [hn]
    simp [edgesFrom, Unit4.vec, physicalList, edgeA, edgeB, edgeC, Prod.mk_add_mk, Prod.ext_iff]
    omega
  rw [he] at h
  exact h

/-- Two ordered path blocks, separated by any prefix and gap. -/
theorem two_blocks_pattern (c : GInt) (pre gap tail : F2Word) :
    (edgesFrom (c + F2Word.sum pre) [Unit4.i] ++
      edgesFrom (c + F2Word.sum pre + F2Word.sum [Unit4.i] + F2Word.sum gap) [Unit4.i, Unit4.negOne]).Sublist
      (edgesFrom c (pre ++ ([Unit4.i] ++ (gap ++ ([Unit4.i, Unit4.negOne] ++ tail))))) := by
  rw [edgesFrom_append, edgesFrom_append, edgesFrom_append, edgesFrom_append]
  have hy : (edgesFrom (c + F2Word.sum pre + F2Word.sum [Unit4.i] + F2Word.sum gap)
      [Unit4.i, Unit4.negOne]).Sublist
      (edgesFrom (c + F2Word.sum pre + F2Word.sum [Unit4.i]) gap ++
        (edgesFrom (c + F2Word.sum pre + F2Word.sum [Unit4.i] + F2Word.sum gap) [Unit4.i, Unit4.negOne] ++
          edgesFrom (c + F2Word.sum pre + F2Word.sum [Unit4.i] + F2Word.sum gap +
            F2Word.sum [Unit4.i, Unit4.negOne]) tail)) := by
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hx := (List.Sublist.refl (edgesFrom (c + F2Word.sum pre) [Unit4.i])).append hy
  exact hx.trans (List.sublist_append_right _ _)

/-- The odd bottom's literal right endpoint. -/
theorem odd_bottom_sum (k : ℕ) : F2Word.sum (oddBottom (run k)) = (2 * denominator k, 1) := by
  have h := sum_oddBottom (run k)
  change F2Word.sum (oddBottom (run k)) + gI = texV1Odd (fracOdd (run k)) at h
  have hf : fracOdd (run k) = ⟨1, denominator k⟩ := BaseTileProps.cur_odd_three (k + 1)
  rw [hf] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [gI, texV1Odd] at h1 h2
  exact Prod.ext h1 (by omega)

/-- The literal three physical edges occur in order on P[0]'s right/top sides. -/
theorem physical_odd_sides (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom (F2Word.sum (oddBottom (run k)))
        (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)) := by
  obtain ⟨w, hw⟩ := odd_bottom_head k
  let m : ℕ := 2 * k + 1
  let gap : F2Word := [Unit4.negOne] ++ zig m ++ [Unit4.i]
  have hn : 2 * (k + 1) = m + 1 := by dsimp [m]; omega
  have hz : zig (2 * (k + 1)) = [Unit4.i, Unit4.negOne] ++ zig m := by
    rw [hn]
    simp [zig, List.replicate_succ, List.flatten_cons]
  have hword : oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg =
      [Unit4.i] ++ ([Unit4.i] ++ (gap ++ ([Unit4.i, Unit4.negOne] ++ w.map Unit4.neg))) := by
    rw [(right_words k).1, hw]
    change [Unit4.i] ++ zig (2 * (k + 1)) ++ [Unit4.i, Unit4.i] ++
      (Unit4.one :: w).map Unit4.neg = _
    rw [hz]
    simp [gap, Unit4.neg, List.append_assoc]
  rw [odd_bottom_sum, hword]
  have h := two_blocks_pattern (2 * denominator k, 1) [Unit4.i] gap (w.map Unit4.neg)
  have hm : (m : ℤ) = denominator k - 3 := by
    dsimp [m, denominator]
    ring
  have hgap : F2Word.sum gap = (-(m : ℤ) - 1, (m : ℤ) + 1) := by
    change F2Word.sum ([Unit4.negOne] ++ (zig m ++ [Unit4.i])) = _
    rw [F2Word_sum_append, F2Word_sum_append, zig_sum]
    simp [F2Word.sum, Unit4.vec, Prod.ext_iff]; ring
  have he : edgesFrom ((2 * denominator k, 1) + F2Word.sum [Unit4.i]) [Unit4.i] ++
      edgesFrom ((2 * denominator k, 1) + F2Word.sum [Unit4.i] + F2Word.sum [Unit4.i] + F2Word.sum gap)
        [Unit4.i, Unit4.negOne] = physicalList k := by
    rw [hgap, hm]
    simp [edgesFrom, Unit4.vec, F2Word.sum, physicalList, edgeA, edgeB, edgeC, Prod.mk_add_mk, Prod.ext_iff]
    omega
  rw [he] at h
  exact h

/-- The odd-side word is a contiguous part of the actual canonical odd boundary walk. -/
theorem odd_sides_sublist_boundary (k : ℕ) :
    (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
      (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)).Sublist (oddBoundary k) := by
  have hw : boundaryWordOf (oddBottom (run k)) (oddRight (run k)) =
      oddBottom (run k) ++ ((oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg) ++
        (F2Word.rev (oddRight (run k))).hat) := by
    simp [boundaryWordOf, hat_rev_eq_map_neg, List.append_assoc]
  have htail : (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
      (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
        ((oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg) ++
          (F2Word.rev (oddRight (run k))).hat)) := by
    have h := List.sublist_append_left
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
        (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg))
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)) +
        F2Word.sum (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg))
        (F2Word.rev (oddRight (run k))).hat)
    rw [← edgesFrom_append] at h
    exact h
  have hf := htail.trans (List.sublist_append_right
    (edgesFrom ((oddP (exitWord k)).getD 0 0) (oddBottom (run k))) _)
  rw [← edgesFrom_append, ← hw] at hf
  exact hf

/-- The named list, in its printed order, embeds in P[0]'s actual right/top sides. -/
theorem physical_odd_actual_side (k : ℕ) :
    (physicalList k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
        (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)) := by
  rw [(actual_offsets k).1, zero_add]
  exact physical_odd_sides k

/-- The canonical odd-boundary selection is exactly the printed three-edge sequence. -/
theorem ordered_physical_eq (k : ℕ) : orderedPhysical k = physicalList k := by
  have h := (isBoundaryWordAt_iff _ _ _).1 ((StandardAll.standardBoundaryWord_all (run k)).1)
  have ht := isBoundaryFrom_translate _ _ ((oddP (exitWord k)).getD 0 0) _ h.2
  have hn : (oddBoundary k).Nodup := by
    simpa only [oddBoundary, Prod.mk_zero_zero, zero_add] using ht.2.1
  have hs := (physical_odd_actual_side k).trans (odd_sides_sublist_boundary k)
  exact (List.Nodup.perm_iff_eq_of_sublist hn (ordered_odd_sublist k) hs).1 (ordered_exact_three k).1

/-- Both actual canonical parent side paths contain the complete ordered physical list. -/
theorem ordered_side_sublists (k : ℕ) :
    (orderedPhysical k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
        (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)) ∧
    (orderedPhysical k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 0 0) ((evenRight (run k)).reverse)) := by
  rw [ordered_physical_eq]
  exact ⟨physical_odd_actual_side k, physical_even_side k⟩

/-- Exact complete physical membership and both ordered canonical side embeddings. -/
theorem ordered_physical_interface (k : ℕ) :
    (orderedPhysical k).Sublist
      (edgesFrom ((oddP (exitWord k)).getD 0 0 + F2Word.sum (oddBottom (run k)))
        (oddRight (run k) ++ (oddBottom (run k)).map Unit4.neg)) ∧
    (orderedPhysical k).Sublist
      (edgesFrom ((oddQ (exitWord k)).getD 0 0) ((evenRight (run k)).reverse)) ∧
    ∀ e : GInt × GInt, e ∈ orderedPhysical k ↔
      e ∈ (oddCells k).boundaryEdges ∧ (e.2, e.1) ∈ (evenCells k).boundaryEdges := by
  refine ⟨(ordered_side_sublists k).1, (ordered_side_sublists k).2, ?_⟩
  intro e
  exact (ordered_physical_iff k e).trans (physical_list_iff k e)

end FLatticePaper.Tiles.ThreeOneVerticalOrderedJ0
