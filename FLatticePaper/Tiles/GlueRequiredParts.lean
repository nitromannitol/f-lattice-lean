import FLatticePaper.Tiles.JointFamily

/-! Gluing prescribed values on required finite parts of parent copies. -/

namespace FLatticePaper.Tiles

open FLatticePaper.Construction

/-- Compatible prescribed parts can be retained while extending their cover to the union of the full copies. -/
theorem glue_required_parts {n : ℕ} (D K : Fin n → Finset Site) (F : Fin n → Site → ℤ)
    (hsub : ∀ i, K i ⊆ D i)
    (hag : ∀ i j x, x ∈ K i → x ∈ K j → F i x = F j x) :
    ∃ (E : Fin n → Finset Site) (g : Site → ℤ),
      (∀ i, K i ⊆ E i ∧ E i ⊆ D i) ∧
      Finset.univ.biUnion E = Finset.univ.biUnion D ∧
      (∀ i x, x ∈ E i → g x = F i x) := by
  classical
  let g : Site → ℤ := fun x =>
    if h : ∃ i, x ∈ K i then F (Classical.choose h) x
    else if h : ∃ i, x ∈ D i then F (Classical.choose h) x else 0
  let E : Fin n → Finset Site := fun i => (D i).filter (fun x => g x = F i x)
  have forced (i : Fin n) (x : Site) (hx : x ∈ K i) : g x = F i x := by
    have h : ∃ j, x ∈ K j := ⟨i, hx⟩
    simp only [g, dif_pos h]
    exact hag _ i x (Classical.choose_spec h) hx
  refine ⟨E, g, ?_, ?_, ?_⟩
  · intro i
    exact ⟨fun x hx => Finset.mem_filter.2 ⟨hsub i hx, forced i x hx⟩, Finset.filter_subset _ _⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (Finset.mem_filter.1 hi).1⟩
    · intro hD
      by_cases hK : ∃ i, x ∈ K i
      · obtain ⟨i, hi⟩ := hK
        exact ⟨i, Finset.mem_filter.2 ⟨hsub i hi, forced i x hi⟩⟩
      · refine ⟨Classical.choose hD, Finset.mem_filter.2 ⟨Classical.choose_spec hD, ?_⟩⟩
        simp only [g, dif_neg hK, dif_pos hD]
  · intro i x hx
    exact (Finset.mem_filter.1 hx).2


open JointFamily

/-- A glue that preserves the required fields inherits the period comparison
when the required parts cover both endpoints of every period overlap. -/
theorem lattice_of_required_values {n : ℕ} (o : PartialOdometer)
    (K : Fin n → Finset Site) (F : Fin n → Field) (v a : Site) (c : ℤ)
    (hval : ∀ i x, x ∈ K i → o.val x = F i x)
    (hcover : ∀ x, x ∈ o.dom → x + v ∈ o.dom →
      ∃ i j, x ∈ K i ∧ x + v ∈ K j)
    (hperiod : ∀ i j x, x ∈ K i → x + v ∈ K j →
      F j (x + v) - F i x - dotS a x = c) :
    LatticeSelfCompatible o v a := by
  refine ⟨c, ?_⟩
  intro x hx hy
  obtain ⟨i, j, hi, hj⟩ := hcover x hx hy
  rw [hval j (x + v) hj, hval i x hi]
  exact hperiod i j x hi hj

end FLatticePaper.Tiles
