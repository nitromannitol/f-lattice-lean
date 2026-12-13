import FLatticePaper.Tiles.CellConnectivity
import FLatticePaper.Tiles.CheckerFree
import FLatticePaper.Tiles.TilingGreen
import FLatticePaper.Tiles.BoundaryWalks
import Mathlib.Data.List.FinRange
import Mathlib.Dynamics.PeriodicPts.Lemmas
import FLatticePaper.Tiles.StackedStringConnected

/-! Simple boundaries of checkerboard-free cell tiles with connected complement. -/

namespace FLatticePaper.Tiles.CellBoundaryFlux

private def cutoff (a b : ℤ) (p : GInt) : ℤ :=
  if p.1 ≤ a ∧ p.2 = b then 1 else 0

private def horizontal (a b : ℤ) (e : GInt × GInt) : ℤ :=
  (if e = ((a,b),(a+1,b)) then 1 else 0) -
    (if e = ((a+1,b),(a,b)) then 1 else 0)

private theorem cutoff_change (a b : ℤ) (p : GInt) (d : Unit4) :
    cutoff a b p - cutoff a b (p + d.vec) =
      vsgn b a (p, p + d.vec) - vsgn (b - 1) a (p, p + d.vec) +
        horizontal a b (p, p + d.vec) := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp [vsgn, cutoff, horizontal, Unit4.vec] <;> split_ifs <;> omega

/-- Each internal vertex cancels from a sum of potential differences along the walk. -/
theorem sum_edge_potential (f : GInt → ℤ) (p : GInt) (w : F2Word) :
    ((edgesFrom p w).map (fun e => f e.1 - f e.2)).sum = f p - f (p + F2Word.sum w) := by
  induction w generalizing p with
  | nil => simp [edgesFrom, F2Word.sum]
  | cons d w ih =>
    simp only [edgesFrom, List.map_cons, List.sum_cons, F2Word_sum_cons, ← add_assoc, ih]
    abel

private theorem sum_cutoff_change (a b : ℤ) (p : GInt) (w : F2Word) :
    ((edgesFrom p w).map (fun e => cutoff a b e.1 - cutoff a b e.2)).sum =
      ((edgesFrom p w).map (vsgn b a)).sum - ((edgesFrom p w).map (vsgn (b - 1) a)).sum +
        ((edgesFrom p w).map (horizontal a b)).sum := by
  induction w generalizing p with
  | nil => simp [edgesFrom]
  | cons d w ih =>
    simp only [edgesFrom, List.map_cons, List.sum_cons, cutoff_change, ih]
    abel

/-- Passing upwards between successive rows changes the signed row count
only across the horizontal edge separating those cells. -/
theorem rowCount_row_step_of_closed (p : GInt) (w : F2Word)
    (hs : F2Word.sum w = 0) (hn : (edgesFrom p w).Nodup) (a b : ℤ) :
    let E := (edgesFrom p w).toFinset
    rowCount E b a - rowCount E (b - 1) a =
      (if ((a+1,b),(a,b)) ∈ E then 1 else 0) -
        (if ((a,b),(a+1,b)) ∈ E then 1 else 0) := by
  classical
  let E := (edgesFrom p w).toFinset
  have h := sum_cutoff_change a b p w
  rw [sum_edge_potential, hs, add_zero, sub_self] at h
  have hsum (f : GInt × GInt → ℤ) : (∑ e ∈ E, f e) = ((edgesFrom p w).map f).sum :=
    List.sum_toFinset _ hn
  rw [← hsum (vsgn b a), ← hsum (vsgn (b - 1) a), ← hsum (horizontal a b)] at h
  change 0 = rowCount E b a - rowCount E (b - 1) a + ∑ e ∈ E, horizontal a b e at h
  simp only [horizontal, Finset.sum_sub_distrib, Finset.sum_ite_eq'] at h
  linarith

private theorem specific_edge_mem (T : CellTile) (c : GInt) (j : Fin 4) :
    cellEdge c j ∈ T.boundaryEdges ↔ c ∈ T ∧ cellOther c j ∉ T := by
  constructor
  · intro h
    obtain ⟨x, hx, i, he, ho⟩ := (mem_cellBoundary_iff T _).mp h
    have hxi : (x, i) = (c, j) := cellEdge_injective he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxi
    exact ⟨hx, ho⟩
  · rintro ⟨hc, ho⟩
    exact (mem_cellBoundary_iff T _).mpr ⟨c, hc, j, rfl, ho⟩

private theorem east_edge_mem (T : CellTile) (a b : ℤ) :
    ((a,b),(a+1,b)) ∈ T.boundaryEdges ↔
      ((a,b) : GInt) ∈ T ∧ ((a,b-1) : GInt) ∉ T := by
  simpa [cellEdge, cellOther, gOne, gI] using specific_edge_mem T (a,b) 0

private theorem west_edge_mem (T : CellTile) (a b : ℤ) :
    ((a+1,b),(a,b)) ∈ T.boundaryEdges ↔
      ((a,b-1) : GInt) ∈ T ∧ ((a,b) : GInt) ∉ T := by
  simpa [cellEdge, cellOther, gOne, gI] using specific_edge_mem T (a,b-1) 2

/-- A closed boundary subwalk has the same signed row count on adjacent
cells on the same side of the entire tile boundary. -/
theorem rowCount_eq_of_adjacent_same_membership {T : CellTile} (p : GInt) (w : F2Word)
    (hs : F2Word.sum w = 0) (hn : (edgesFrom p w).Nodup)
    (hsub : (edgesFrom p w).toFinset ⊆ T.boundaryEdges)
    {x y : GInt} (hxy : CellAdj x y) (hmem : x ∈ T ↔ y ∈ T) :
    rowCount (edgesFrom p w).toFinset x.2 x.1 = rowCount (edgesFrom p w).toFinset y.2 y.1 := by
  let E := (edgesFrom p w).toFinset
  have alongRow (a b : ℤ) (h : ((a-1,b) : GInt) ∈ T ↔ ((a,b) : GInt) ∈ T) :
      rowCount E b (a-1) = rowCount E b a := by
    have hn' : ((a,b),(a,b+1)) ∉ E := by
      intro he
      obtain ⟨hleft, hright⟩ := (north_mem T a b).mp (hsub he)
      exact hright (h.mp hleft)
    have hs' : ((a,b+1),(a,b)) ∉ E := by
      intro he
      obtain ⟨hright, hleft⟩ := (south_mem T a b).mp (hsub he)
      exact hleft (h.mpr hright)
    have hstep := rowCount_sub E b a
    rw [if_neg hn', if_neg hs'] at hstep
    omega
  have acrossRows (a b : ℤ) (h : ((a,b-1) : GInt) ∈ T ↔ ((a,b) : GInt) ∈ T) :
      rowCount E (b-1) a = rowCount E b a := by
    have he' : ((a,b),(a+1,b)) ∉ E := by
      intro he
      obtain ⟨hupper, hlower⟩ := (east_edge_mem T a b).mp (hsub he)
      exact hlower (h.mpr hupper)
    have hw' : ((a+1,b),(a,b)) ∉ E := by
      intro he
      obtain ⟨hlower, hupper⟩ := (west_edge_mem T a b).mp (hsub he)
      exact hupper (h.mp hlower)
    have hstep := rowCount_row_step_of_closed p w hs hn a b
    change rowCount E b a - rowCount E (b-1) a =
      (if ((a+1,b),(a,b)) ∈ E then 1 else 0) -
        (if ((a,b),(a+1,b)) ∈ E then 1 else 0) at hstep
    rw [if_neg hw', if_neg he'] at hstep
    omega
  obtain ⟨a, b⟩ := x
  rcases hxy with rfl | rfl | rfl | rfl
  · simpa [gOne] using alongRow (a+1) b (by simpa [gOne] using hmem)
  · simpa [gOne] using (alongRow a b (by simpa [gOne] using hmem.symm)).symm
  · simpa [gI] using acrossRows a (b+1) (by simpa [gI] using hmem)
  · simpa [gI] using (acrossRows a b (by simpa [gI] using hmem.symm)).symm

/-- The count is constant along any cell path staying inside the tile or its complement. -/
theorem rowCount_eq_of_same_region_path {T : CellTile} (p : GInt) (w : F2Word)
    (hs : F2Word.sum w = 0) (hn : (edgesFrom p w).Nodup)
    (hsub : (edgesFrom p w).toFinset ⊆ T.boundaryEdges)
    {x y : GInt} (hxy : Relation.ReflTransGen
      (fun a b : GInt => CellAdj a b ∧ (a ∈ T ↔ b ∈ T)) x y) :
    rowCount (edgesFrom p w).toFinset x.2 x.1 = rowCount (edgesFrom p w).toFinset y.2 y.1 := by
  induction hxy with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (rowCount_eq_of_adjacent_same_membership p w hs hn hsub hstep.1 hstep.2)

/-- Crossing an oriented tile boundary from its incident cell to the exterior
increases the signed row count exactly when the subwalk uses that edge. -/
theorem rowCount_jump_at_boundary {T : CellTile} (p : GInt) (w : F2Word)
    (hs : F2Word.sum w = 0) (hn : (edgesFrom p w).Nodup)
    (hsub : (edgesFrom p w).toFinset ⊆ T.boundaryEdges)
    (c : GInt) (j : Fin 4) (hc : c ∈ T) (ho : cellOther c j ∉ T) :
    let E := (edgesFrom p w).toFinset
    rowCount E (cellOther c j).2 (cellOther c j).1 - rowCount E c.2 c.1 =
      if cellEdge c j ∈ E then 1 else 0 := by
  let E := (edgesFrom p w).toFinset
  obtain ⟨a, b⟩ := c
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl | rfl
  · have hrev : ((a+1,b),(a,b)) ∉ E := fun he =>
      ho (by simpa [cellOther, gOne, gI] using ((west_edge_mem T a b).mp (hsub he)).1)
    have hstep := rowCount_row_step_of_closed p w hs hn a b
    change rowCount E b a - rowCount E (b-1) a =
      (if ((a+1,b),(a,b)) ∈ E then 1 else 0) -
        (if ((a,b),(a+1,b)) ∈ E then 1 else 0) at hstep
    rw [if_neg hrev] at hstep
    have hjump : rowCount E (b-1) a - rowCount E b a =
        (if ((a,b),(a+1,b)) ∈ E then 1 else 0) := by omega
    simpa [E, cellOther, cellEdge, gOne, gI] using hjump
  · have hrev : ((a+1,b+1),(a+1,b)) ∉ E := fun he =>
      ho (by simpa [cellOther, gOne, gI] using ((south_mem T (a+1) b).mp (hsub he)).1)
    have hstep := rowCount_sub E b (a+1)
    rw [if_neg hrev, add_sub_cancel_right, sub_zero] at hstep
    simpa [E, cellOther, cellEdge, gOne, gI] using hstep
  · have hrev : ((a,b+1),(a+1,b+1)) ∉ E := fun he =>
      ho (by simpa [cellOther, gOne, gI] using ((east_edge_mem T a (b+1)).mp (hsub he)).1)
    have hstep := rowCount_row_step_of_closed p w hs hn a (b+1)
    change rowCount E (b+1) a - rowCount E (b+1-1) a =
      (if ((a+1,b+1),(a,b+1)) ∈ E then 1 else 0) -
        (if ((a,b+1),(a+1,b+1)) ∈ E then 1 else 0) at hstep
    rw [if_neg hrev, add_sub_cancel_right, sub_zero] at hstep
    simpa [E, cellOther, cellEdge, gOne, gI] using hstep
  · have hrev : ((a,b),(a,b+1)) ∉ E := fun he =>
      ho (by simpa [cellOther, gOne, gI] using ((north_mem T a b).mp (hsub he)).1)
    have hstep := rowCount_sub E b a
    rw [if_neg hrev] at hstep
    have hjump : rowCount E b (a-1) - rowCount E b a =
        (if ((a,b+1),(a,b)) ∈ E then 1 else 0) := by omega
    simpa [E, cellOther, cellEdge, gOne, gI] using hjump

/-- When the tile and its complement are both edge-connected, any nonempty
closed boundary subwalk already contains every directed boundary edge. -/
theorem boundary_eq_of_nonempty_closed_subwalk {T : CellTile} (p : GInt) (w : F2Word)
    (hs : F2Word.sum w = 0) (hn : (edgesFrom p w).Nodup)
    (hsub : (edgesFrom p w).toFinset ⊆ T.boundaryEdges)
    (hE : (edgesFrom p w).toFinset.Nonempty) (hconn : EdgeConnected T)
    (hext : ∀ x ∉ T, ∀ y ∉ T, Relation.ReflTransGen
      (fun a b : GInt => a ∉ T ∧ b ∉ T ∧ CellAdj a b) x y) :
    (edgesFrom p w).toFinset = T.boundaryEdges := by
  let E := (edgesFrom p w).toFinset
  obtain ⟨e, he⟩ := hE
  obtain ⟨c, hc, i, rfl, hco⟩ := (mem_cellBoundary_iff T e).mp (hsub he)
  apply Finset.Subset.antisymm hsub
  intro e' he'
  obtain ⟨d, hd, j, rfl, hdo⟩ := (mem_cellBoundary_iff T e').mp he'
  have hinside : rowCount E c.2 c.1 = rowCount E d.2 d.1 :=
    rowCount_eq_of_same_region_path p w hs hn hsub
      (rtg_mono' (fun _ _ h => ⟨h.2.2, iff_of_true h.1 h.2.1⟩) (hconn c hc d hd))
  have houtside : rowCount E (cellOther c i).2 (cellOther c i).1 =
      rowCount E (cellOther d j).2 (cellOther d j).1 :=
    rowCount_eq_of_same_region_path p w hs hn hsub
      (rtg_mono' (fun _ _ h => ⟨h.2.2, iff_of_false h.1 h.2.1⟩) (hext _ hco _ hdo))
  have hcjump := rowCount_jump_at_boundary p w hs hn hsub c i hc hco
  have hdjump := rowCount_jump_at_boundary p w hs hn hsub d j hd hdo
  change rowCount E (cellOther c i).2 (cellOther c i).1 - rowCount E c.2 c.1 =
    if cellEdge c i ∈ E then 1 else 0 at hcjump
  change rowCount E (cellOther d j).2 (cellOther d j).1 - rowCount E d.2 d.1 =
    if cellEdge d j ∈ E then 1 else 0 at hdjump
  rw [if_pos he, hinside, houtside] at hcjump
  by_contra hmissing
  rw [if_neg hmissing] at hdjump
  omega


end FLatticePaper.Tiles.CellBoundaryFlux

namespace FLatticePaper.Tiles.SimpleCellConnectedComplement


private theorem outgoing_of_transition {T : CellTile} (v : GInt)
    (h : (v ∈ T ∧ v - gI ∉ T) ∨ (v - gOne ∈ T ∧ v ∉ T) ∨
      (v - gOne - gI ∈ T ∧ v - gOne ∉ T) ∨
      (v - gI ∈ T ∧ v - gOne - gI ∉ T)) :
    ∃ w, (v, w) ∈ T.boundaryEdges := by
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ⟨v + gOne, (mem_cellBoundary_iff T _).mpr ⟨v, hp, 0, rfl, hq⟩⟩
  · refine ⟨v + gI, (mem_cellBoundary_iff T _).mpr ⟨v - gOne, hp, 1, ?_, ?_⟩⟩
    · simp [cellEdge]
    · simpa only [cellOther, sub_add_cancel] using hq
  · refine ⟨v - gOne, (mem_cellBoundary_iff T _).mpr ⟨v - gOne - gI, hp, 2, ?_, ?_⟩⟩
    · simp only [cellEdge]
      congr 1 <;> abel
    · simpa only [cellOther, sub_add_cancel] using hq
  · refine ⟨v - gI, (mem_cellBoundary_iff T _).mpr ⟨v - gI, hp, 3, ?_, ?_⟩⟩
    · simp [cellEdge]
    · simpa only [cellOther, sub_sub, add_comm] using hq

/-- An incoming cell-boundary edge always has an outgoing successor. -/
theorem successor_of_incoming {T : CellTile} {u v : GInt}
    (he : (u, v) ∈ T.boundaryEdges) : ∃ w, (v, w) ∈ T.boundaryEdges := by
  obtain ⟨c, hc, i, he, ho⟩ := (mem_cellBoundary_iff T _).mp he
  have hv := congrArg Prod.snd he
  have hin : v ∈ T ∨ v - gOne ∈ T ∨ v - gOne - gI ∈ T ∨ v - gI ∈ T := by
    fin_cases i
    · apply Or.inr ∘ Or.inl
      change c + gOne = v at hv
      simpa only [← hv, add_sub_cancel_right] using hc
    · apply Or.inr ∘ Or.inr ∘ Or.inl
      change c + gOne + gI = v at hv
      rwa [← hv, show c + gOne + gI - gOne - gI = c by abel]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      change c + gI = v at hv
      simpa only [← hv, add_sub_cancel_right] using hc
    · left
      change c = v at hv
      exact hv ▸ hc
  have hout : v ∉ T ∨ v - gOne ∉ T ∨ v - gOne - gI ∉ T ∨ v - gI ∉ T := by
    fin_cases i
    · apply Or.inr ∘ Or.inr ∘ Or.inl
      change c + gOne = v at hv
      simpa only [← hv, add_sub_cancel_right, cellOther] using ho
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      change c + gOne + gI = v at hv
      simpa only [← hv, add_sub_cancel_right, cellOther] using ho
    · left
      change c + gI = v at hv
      simpa only [← hv, cellOther] using ho
    · apply Or.inr ∘ Or.inl
      change c = v at hv
      simpa only [← hv, cellOther] using ho
  apply outgoing_of_transition v
  tauto

/-- A checkerboard-free vertex reached by a boundary edge has one directed successor. -/
theorem unique_successor_of_incoming {T : CellTile} {u v : GInt}
    (he : (u, v) ∈ T.boundaryEdges) (hv : ¬ CheckerboardAt T v) :
    ∃! w, (v, w) ∈ T.boundaryEdges := by
  obtain ⟨w, hw⟩ := successor_of_incoming he
  refine ⟨w, hw, fun x hx => ?_⟩
  by_contra hne
  exact hv (checkerboard_of_two_out T v x w hx hw hne)

private theorem incoming_chart (T : CellTile) (v a : GInt) (he : (a, v) ∈ T.boundaryEdges) :
    (a = v - gOne ∧ v - gOne ∈ T ∧ v - gOne - gI ∉ T) ∨
    (a = v - gI ∧ v - gOne - gI ∈ T ∧ v - gI ∉ T) ∨
    (a = v + gOne ∧ v - gI ∈ T ∧ v ∉ T) ∨
    (a = v + gI ∧ v ∈ T ∧ v - gOne ∉ T) := by
  obtain ⟨c, hc, i, he, ho⟩ := (mem_cellBoundary_iff T _).mp he
  have hv := congrArg Prod.snd he
  have ha := congrArg Prod.fst he
  fin_cases i
  · change c + gOne = v at hv
    change c = a at ha
    left
    rw [← hv, ← ha, add_sub_cancel_right]
    exact ⟨rfl, hc, ho⟩
  · change c + gOne + gI = v at hv
    change c + gOne = a at ha
    apply Or.inr ∘ Or.inl
    rw [← hv, ← ha, add_sub_cancel_right]
    rw [show c + gOne + gI - gOne - gI = c by abel]
    exact ⟨rfl, hc, ho⟩
  · change c + gI = v at hv
    change c + gOne + gI = a at ha
    apply Or.inr ∘ Or.inr ∘ Or.inl
    rw [← hv, ← ha, add_sub_cancel_right]
    exact ⟨by abel, hc, ho⟩
  · change c = v at hv
    change c + gI = a at ha
    apply Or.inr ∘ Or.inr ∘ Or.inr
    rw [← hv, ← ha]
    exact ⟨rfl, hc, ho⟩

/-- Two distinct directed edges entering a vertex force a checkerboard there. -/
theorem checkerboard_of_two_incoming (T : CellTile) (v a b : GInt)
    (ha : (a, v) ∈ T.boundaryEdges) (hb : (b, v) ∈ T.boundaryEdges) (hne : a ≠ b) :
    CheckerboardAt T v := by
  rcases incoming_chart T v a ha with ⟨rfl, p₁, q₁⟩ | ⟨rfl, p₁, q₁⟩ | ⟨rfl, p₁, q₁⟩ | ⟨rfl, p₁, q₁⟩ <;>
    rcases incoming_chart T v b hb with ⟨rfl, p₂, q₂⟩ | ⟨rfl, p₂, q₂⟩ | ⟨rfl, p₂, q₂⟩ | ⟨rfl, p₂, q₂⟩ <;>
    first
    | exact absurd rfl hne
    | exact absurd p₁ q₂
    | exact absurd p₂ q₁
    | exact Or.inr ⟨p₁, p₂, q₂, q₁⟩
    | exact Or.inr ⟨p₂, p₁, q₁, q₂⟩
    | exact Or.inl ⟨p₂, p₁, q₂, q₁⟩
    | exact Or.inl ⟨p₁, p₂, q₁, q₂⟩

/-- The finite type of directed boundary edges of the cell tile. -/
abbrev BoundaryEdge (T : CellTile) := {e : GInt × GInt // e ∈ T.boundaryEdges}

private noncomputable def next (T : CellTile) (e : BoundaryEdge T) : BoundaryEdge T :=
  let h := successor_of_incoming e.property
  ⟨(e.val.2, Classical.choose h), Classical.choose_spec h⟩

private theorem next_injective (T : CellTile) (hT : ∀ v, ¬ CheckerboardAt T v) :
    Function.Injective (next T) := by
  intro e f h
  have hend : e.val.2 = f.val.2 := congrArg (fun x : BoundaryEdge T => x.val.1) h
  have hf : (f.val.1, e.val.2) ∈ T.boundaryEdges := by
    rw [hend]
    exact f.property
  apply Subtype.ext
  apply Prod.ext _ hend
  by_contra hne
  exact hT e.val.2 (checkerboard_of_two_incoming T e.val.2 e.val.1 f.val.1 e.property hf hne)

/-- Following directed edges is a permutation of all boundary edges when there are no checkerboards. -/
noncomputable def successorPerm (T : CellTile) (hT : ∀ v, ¬ CheckerboardAt T v) :
    Equiv.Perm (BoundaryEdge T) :=
  Equiv.ofBijective (next T)
    ⟨next_injective T hT, Finite.surjective_of_injective (next_injective T hT)⟩

/-- The next edge starts where the current edge ends. -/
theorem successorPerm_start (T : CellTile) (hT : ∀ v, ¬ CheckerboardAt T v)
    (e : BoundaryEdge T) : (successorPerm T hT e).val.1 = e.val.2 := rfl

open Function

/-- Every directed edge returns to itself after a positive number of
successor steps, and the earlier edges in that traversal are distinct. -/
theorem boundaryEdge_periodic (T : CellTile) (hT : ∀ v, ¬ CheckerboardAt T v)
    (e : BoundaryEdge T) :
    ∃ n : ℕ, 0 < n ∧ (successorPerm T hT)^[n] e = e ∧
      ∀ i < n, ∀ j < n, (successorPerm T hT)^[i] e = (successorPerm T hT)^[j] e → i = j := by
  let f : BoundaryEdge T → BoundaryEdge T := successorPerm T hT
  have hp : e ∈ Function.periodicPts f := by
    rw [(Function.injective_iff_periodicPts_eq_univ).1 (successorPerm T hT).injective]
    exact Set.mem_univ e
  refine ⟨Function.minimalPeriod f e, Function.minimalPeriod_pos_of_mem_periodicPts hp,
    Function.iterate_minimalPeriod, ?_⟩
  intro i hi j hj hij
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp hij

open BoundaryWalks

/-- Every directed cell edge has one of the four signed unit directions. -/
private theorem direction_exists {T : CellTile} (e : BoundaryEdge T) :
    ∃ d : Unit4, e.val.1 + d.vec = e.val.2 := by
  obtain ⟨⟨a, b⟩, he⟩ := e
  rcases boundary_out T a b he with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · exact ⟨.one, rfl⟩
  · exact ⟨.i, rfl⟩
  · exact ⟨.negOne, by simp [Unit4.vec, gOne, sub_eq_add_neg]⟩
  · exact ⟨.negI, by simp [Unit4.vec, gI, sub_eq_add_neg]⟩

private noncomputable def direction {T : CellTile} (e : BoundaryEdge T) : Unit4 :=
  Classical.choose (direction_exists e)

private theorem direction_spec {T : CellTile} (e : BoundaryEdge T) :
    e.val.1 + (direction e).vec = e.val.2 :=
  Classical.choose_spec (direction_exists e)

private noncomputable def orbitWord {T : CellTile} (hT : ∀ v, ¬ CheckerboardAt T v) :
    BoundaryEdge T → ℕ → F2Word
  | _, 0 => []
  | e, n + 1 => direction e :: orbitWord hT (successorPerm T hT e) n

private theorem edgesFrom_orbitWord {T : CellTile} (hT : ∀ v, ¬ CheckerboardAt T v)
    (e : BoundaryEdge T) (n : ℕ) :
    edgesFrom e.val.1 (orbitWord hT e n) =
      List.ofFn (fun j : Fin n => ((successorPerm T hT)^[j.val] e).val) := by
  induction n generalizing e with
  | zero => simp [orbitWord, edgesFrom]
  | succ n ih =>
    rw [orbitWord, edgesFrom, direction_spec, List.ofFn_succ]
    change e.val :: edgesFrom e.val.2 (orbitWord hT (successorPerm T hT e) n) =
      e.val :: List.ofFn (fun j : Fin n => ((successorPerm T hT)^[j.val + 1] e).val)
    rw [← successorPerm_start T hT e, ih]
    simp only [Function.iterate_succ_apply]

private theorem orbitWord_endpoint {T : CellTile} (hT : ∀ v, ¬ CheckerboardAt T v)
    (e : BoundaryEdge T) (n : ℕ) :
    e.val.1 + F2Word.sum (orbitWord hT e n) = ((successorPerm T hT)^[n] e).val.1 := by
  induction n generalizing e with
  | zero => simp [orbitWord, F2Word.sum]
  | succ n ih =>
    rw [orbitWord, F2Word_sum_cons, ← add_assoc, direction_spec, Function.iterate_succ_apply]
    exact ih (successorPerm T hT e)

-- Use the same lower-left normalization as the rotation and translation proof.
private theorem bottom_edge {T : CellTile} (ht : T.Nonempty) :
    ∃ p, IsLowerLeft T p ∧ (p, p + gOne) ∈ T.boundaryEdges := by
  obtain ⟨b, hb, hmin⟩ := T.exists_min_image Prod.snd ht
  obtain ⟨p, hp, hleft⟩ := (T.filter fun c => c.2 = b.2).exists_min_image Prod.fst
    ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨hpT, hrow⟩ := Finset.mem_filter.mp hp
  have hy (c : GInt) (hc : c ∈ T) : p.2 ≤ c.2 := hrow ▸ hmin c hc
  refine ⟨p, ⟨Finset.mem_biUnion.mpr ⟨p, hpT, by simp [cellCorners]⟩, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := Finset.mem_biUnion.mp hz
    have hqz' : q.1 ≤ z.1 ∧ q.2 ≤ z.2 := by
      simp only [cellCorners, Finset.mem_insert, Finset.mem_singleton] at hqz
      rcases hqz with rfl | rfl | rfl | rfl <;> simp [gOne, gI]
    refine ⟨(hy q hq).trans hqz'.2, fun he => ?_⟩
    have hr : q.2 = b.2 := by have := hy q hq; omega
    exact (hleft q (Finset.mem_filter.mpr ⟨hq, hr⟩)).trans hqz'.1
  · apply (mem_cellBoundary_iff T _).mpr
    refine ⟨p, hpT, 0, rfl, fun hn => ?_⟩
    have hbad := hy (cellOther p 0) hn
    simp [cellOther, gI] at hbad

/-- The first return of a directed boundary edge gives a nonempty closed
subwalk whose edges are distinct and belong to the boundary. -/
theorem nonempty_closed_boundary_orbit {T : CellTile} (hT : ∀ v, ¬ CheckerboardAt T v)
    (e : BoundaryEdge T) :
    ∃ w, F2Word.sum w = 0 ∧ (edgesFrom e.val.1 w).Nodup ∧
      (edgesFrom e.val.1 w).toFinset ⊆ T.boundaryEdges ∧
      (edgesFrom e.val.1 w).toFinset.Nonempty := by
  classical
  obtain ⟨n, hn, hreturn, hinj⟩ := boundaryEdge_periodic T hT e
  refine ⟨orbitWord hT e n, ?_, ?_, ?_, ?_⟩
  · have hz := orbitWord_endpoint hT e n
    rw [hreturn] at hz
    exact add_left_cancel (hz.trans (add_zero e.val.1).symm)
  · rw [edgesFrom_orbitWord, List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    exact hinj a.val a.isLt b.val b.isLt (Subtype.ext hab)
  · rw [edgesFrom_orbitWord]
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    exact ((successorPerm T hT)^[j.val] e).property
  · rw [edgesFrom_orbitWord]
    refine ⟨e.val, List.mem_toFinset.mpr (List.mem_ofFn.mpr ?_)⟩
    exact ⟨⟨0, hn⟩, rfl⟩

/-- A nonempty edge-connected, checkerboard-free tile with edge-connected
complement has one simple boundary through its canonical lower-left vertex. -/
theorem simple_of_edgeConnected_complement {T : CellTile} (hn : T.Nonempty)
    (hT : ∀ v, ¬ CheckerboardAt T v) (hconn : EdgeConnected T)
    (hext : ∀ x ∉ T, ∀ y ∉ T, Relation.ReflTransGen
      (fun a b : GInt => a ∉ T ∧ b ∉ T ∧ CellAdj a b) x y) :
    IsSimpleTile T := by
  obtain ⟨c, hc, he⟩ := bottom_edge hn
  obtain ⟨w, hsum, hnodup, hsubset, hnonempty⟩ :=
    nonempty_closed_boundary_orbit hT ⟨(c, c + gOne), he⟩
  have heq := CellBoundaryFlux.boundary_eq_of_nonempty_closed_subwalk
    c w hsum hnodup hsubset hnonempty hconn hext
  have hword := (isBoundaryWordAt_iff T c w).2 ⟨hc, hsum, hnodup, heq⟩
  exact ⟨⟨c, w, hword, walk_dropLast_nodup T c w hword hT⟩, hconn⟩

end FLatticePaper.Tiles.SimpleCellConnectedComplement

namespace FLatticePaper.Tiles

private theorem cellAdj_of_adj4 {x y : GInt} (h : Adj4 x y) : CellAdj x y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (by simpa [gOne] using h1) (by simpa [gOne] using h2))
  · exact Or.inr (Or.inl (Prod.ext (by simpa [gOne] using h1) (by simpa [gOne] using h2)))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext (by simpa [gI] using h1) (by simpa [gI] using h2))))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext (by simpa [gI] using h1) (by simpa [gI] using h2))))

/-- The finite `HoleFree` certificate gives edge paths between any two exterior cells. -/
theorem complement_edgeConnected_of_holeFree {T : CellTile} (h : HoleFree T) :
    ∀ x ∉ T, ∀ y ∉ T, Relation.ReflTransGen
      (fun a b : GInt => a ∉ T ∧ b ∉ T ∧ CellAdj a b) x y := by
  intro x hx y hy
  let U := insert x (insert y T)
  let size (z : GInt) : ℤ := |z.1| + |z.2|
  obtain ⟨c, _, hmax⟩ := U.exists_max_image size ⟨x, by simp [U]⟩
  let m : ℤ := size c + 1
  have hbox (z : GInt) (hz : z ∈ U) : -m < z.1 ∧ z.1 < m ∧ -m < z.2 ∧ z.2 < m := by
    have hsize := hmax z hz
    dsimp [m, size] at hsize ⊢
    have hxlo := neg_abs_le z.1
    have hxhi := le_abs_self z.1
    have hylo := neg_abs_le z.2
    have hyhi := le_abs_self z.2
    have hx0 := abs_nonneg z.1
    have hy0 := abs_nonneg z.2
    omega
  have hs z (hz : z ∈ T) := hbox z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
  have path (z : GInt) (hz : z ∉ T) (hzU : z ∈ U) : Relation.ReflTransGen
      (fun a b : GInt => a ∉ T ∧ b ∉ T ∧ CellAdj a b) z (-m, -m) := by
    obtain ⟨ha, hb, hc, hd⟩ := hbox z hzU
    exact rtg_mono' (fun _ _ ht => ⟨ht.1.2.2.2.2, ht.2.1.2.2.2.2, cellAdj_of_adj4 ht.2.2⟩)
      (h (-m) m (-m) m hs z ⟨ha.le, hb.le, hc.le, hd.le, hz⟩)
  exact (path x hx (by simp [U])).trans (cellRel_rtg_symm
    (fun _ _ hstep => ⟨hstep.2.1, hstep.1, cellAdj_symm hstep.2.2⟩) (path y hy (by simp [U])))

/-- A nonempty edge-connected, checkerboard-free cell tile with no holes is simple. -/
theorem simple_of_holeFree {T : CellTile} (hn : T.Nonempty)
    (hT : ∀ v, ¬ CheckerboardAt T v) (hconn : EdgeConnected T) (hext : HoleFree T) :
    IsSimpleTile T :=
  SimpleCellConnectedComplement.simple_of_edgeConnected_complement hn hT hconn
    (complement_edgeConnected_of_holeFree hext)

end FLatticePaper.Tiles
