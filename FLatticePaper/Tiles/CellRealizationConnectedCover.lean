import FLatticePaper.Tiles.CellRealizationReduction

/-! Finite connected covers of an exact prescribed cell intersection. -/

namespace FLatticePaper.Tiles.CellRealizationConnectedCover

open CellRealizationReduction

private def Allowed (excluded : Finset GInt) (c : GInt) : Prop :=
  Disjoint (cellCorners c) excluded

private def AllowedStep (excluded : Finset GInt) (a b : GInt) : Prop :=
  Allowed excluded a ∧ Allowed excluded b ∧ CellAdj a b

private theorem singleton_connected (a : GInt) : EdgeConnected ({a} : CellTile) := by
  intro x hx y hy
  simp only [Finset.mem_singleton] at hx hy
  subst x y
  exact .refl

private theorem path_cover {F : Finset GInt} {a b : GInt} (ha : Allowed F a)
    (h : Relation.ReflTransGen (AllowedStep F) a b) :
    ∃ C : CellTile, a ∈ C ∧ b ∈ C ∧ EdgeConnected C ∧ ∀ c ∈ C, Allowed F c := by
  induction h with
  | refl =>
    refine ⟨{a}, by simp, by simp, singleton_connected a, ?_⟩
    intro c hc
    simpa using (Finset.mem_singleton.mp hc).symm ▸ ha
  | tail _ hstep ih =>
    obtain ⟨C, haC, hbC, hconn, hallowed⟩ := ih
    refine ⟨insert _ C, Finset.mem_insert_of_mem haC, Finset.mem_insert_self _ _, ?_, ?_⟩
    · apply edgeConnectedIn_of_core hconn (Finset.subset_insert _ _)
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Or.inr ⟨_, hbC, hstep.2.2⟩
      · exact Or.inl hc
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hstep.2.1
      · exact hallowed c hc

private theorem finite_cover (F S : Finset GInt) {a : GInt} (ha : Allowed F a)
    (h : ∀ x ∈ S, ∃ b, x ∈ cellCorners b ∧
      Relation.ReflTransGen (AllowedStep F) a b) :
    ∃ C : CellTile, a ∈ C ∧ EdgeConnected C ∧ S ⊆ C.vertices ∧ ∀ c ∈ C, Allowed F c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{a}, by simp, singleton_connected a, by simp, ?_⟩
    intro c hc
    simpa using (Finset.mem_singleton.mp hc).symm ▸ ha
  | insert x S _ ih =>
    obtain ⟨C, haC, hconn, hcovered, hallow⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨b, hxb, hab⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨B, haB, hbB, hBconn, hBallow⟩ := path_cover ha hab
    refine ⟨C ∪ B, Finset.mem_union_left _ haC, edgeConnectedIn_union hconn hBconn haC haB, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_union_right _ hbB, hxb⟩
      · obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp (hcovered hy)
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_union_left _ hc, hyc⟩
    · intro c hc
      exact (Finset.mem_union.mp hc).elim (hallow c) (hBallow c)

/-- All required sites admit an exact connected realization iff a single allowed component reaches each site. -/
theorem connected_realization_iff (A S : Finset GInt) :
    (∃ C : CellTile, C.Nonempty ∧ EdgeConnected C ∧ C.vertices ∩ A = S) ↔
    S ⊆ A ∧ ∃ a, Disjoint (cellCorners a) (A \ S) ∧
      ∀ x ∈ S, ∃ b, x ∈ cellCorners b ∧
        Relation.ReflTransGen (fun c d =>
          Disjoint (cellCorners c) (A \ S) ∧ Disjoint (cellCorners d) (A \ S) ∧ CellAdj c d) a b := by
  constructor
  · rintro ⟨C, ⟨a, ha⟩, hconn, hC⟩
    obtain ⟨hSubA, hSubC, hAllowed⟩ := intersection_iff.mp hC
    refine ⟨hSubA, a, hAllowed a ha, ?_⟩
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp (hSubC hx)
    exact ⟨b, hxb, rtg_mono' (fun c d hcd =>
      ⟨hAllowed c hcd.1, hAllowed d hcd.2.1, hcd.2.2⟩) (hconn a ha b hb)⟩
  · rintro ⟨hSubA, a, ha, h⟩
    obtain ⟨C, haC, hconn, hcovered, hallow⟩ := finite_cover (A \ S) S ha h
    exact ⟨C, ⟨a, haC⟩, hconn, intersection_iff.mpr ⟨hSubA, hcovered, hallow⟩⟩

end FLatticePaper.Tiles.CellRealizationConnectedCover
