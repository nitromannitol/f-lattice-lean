import FLatticePaper.Section9.IdentStatements
import FLatticePaper.Section9.SlopeGrid.PhysicalMixed

/-! # Proposition "Identification" by induction on the word (fl-a 966–1069)

Strong induction on the length of a physical word. At a base word `3^k` the identification is
Lemma "Base readings". At a nonbase word every leaf of the tile decomposition is determined by
the part of the tile up to a constant (the leaves with a source by the identification at shorter
words, the initial letters directly); since the tile odometer respects its leaves, the reading of
each leaf is the tile odometer plus a constant of the leaf; on the physical grid itself two leaves
with a common site have the same constant, so one constant serves all leaves, and the leaves cover
the tile. -/

namespace FLatticePaper.Section9.Ident

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Section9.SlopeGrid
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.StandardClause

/-- The physical grid of a physical word is an ambient grid. -/
private theorem ambient_physGrid {w : Word} (hw : Physical w) (t : TileType) :
    Ambient (physGrid w t) :=
  ⟨⟨physProfile w t, (gridFun_spec (admissible_physProfile hw t)).1⟩, physicalC_physGrid' hw t⟩

/-- A physical base word is a power of `3`. -/
private theorem eq_replicate_three {w : Word} (hw : Physical w) (hb : Standard.IsBase w) :
    w = List.replicate w.length Digit.three := by
  rcases hb with rfl | h3 | h2
  · rfl
  · exact List.eq_replicate_iff.2 ⟨rfl, h3⟩
  · rcases w with _ | ⟨d, u⟩
    · rfl
    · have hd := h2 d List.mem_cons_self
      subst hd
      rcases hw with h | h | h <;> simp at h

/-- The step at a nonbase physical word: the part of the tile determines the tile odometer up
to one constant on the whole tile. -/
private theorem detAt_step (hL : LeafStatement) (hLet : LetterStatement) (hC : CoverStatement)
    (hM : MeetStatement) {f : Word → JSlice} (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    {w : Word} (hw : Physical w) (hb : ¬ Standard.IsBase w) (t : TileType)
    (hR : ∀ l ∈ leaves f w t, l.src ≠ none → LeafDetermined w t l) : DetAt f w t := by
  have hdet : ∀ l ∈ leaves f w t, LeafDetermined w t l := by
    intro l hl
    by_cases hs : l.src = none
    · exact hLet f hf w hw hb t l hl hs
    · exact hR l hl hs
  obtain ⟨-, ⟨-, hresp⟩, -⟩ := hL f hf w hw hb t
  -- the constant of each leaf against the tile odometer
  have hconst : ∀ l ∈ leaves f w t, ∃ C : ℤ, ∀ U : ℤ → ℤ → ℤ, Ambient U →
      (∀ p ∈ physPart w t, U p.1 p.2 = physGrid w t p.1 p.2) →
        ∀ x ∈ l.sites, invField U x = (t.odometer f w).val x + C := by
    intro l hl
    obtain ⟨c, hc⟩ := hdet l hl
    obtain ⟨b, hbv⟩ := hresp l.piece (List.mem_map.2 ⟨l, hl, rfl⟩)
    refine ⟨c - b, fun U hU hag x hx => ?_⟩
    rw [hc U hU hag x hx, hbv x hx.1 hx.2.1]
    ring
  choose! C hC' using hconst
  have hamb := ambient_physGrid hw t
  have hnat : ∀ p ∈ physPart w t, physGrid w t p.1 p.2 = physGrid w t p.1 p.2 :=
    fun _ _ => rfl
  -- leaves meeting at a common site have the same constant
  have hmeet : ∀ l l', Relation.ReflTransGen (LeavesMeet f w t) l l' → C l = C l' := by
    intro l l' h
    induction h with
    | refl => rfl
    | tail _ hm ih =>
      obtain ⟨hl₁, hl₂, x, hx₁, hx₂⟩ := hm
      rw [ih]
      have e₁ := hC' _ hl₁ _ hamb hnat x hx₁
      have e₂ := hC' _ hl₂ _ hamb hnat x hx₂
      omega
  rcases hls : leaves f w t with _ | ⟨l₀, rest⟩
  · refine ⟨0, fun U _ _ x hx => ?_⟩
    obtain ⟨l, hl, -⟩ := hC f hf w hw hb t x hx
    rw [hls] at hl
    simp at hl
  · have hl₀ : l₀ ∈ leaves f w t := by rw [hls]; exact List.mem_cons_self
    refine ⟨C l₀, fun U hU hag x hx => ?_⟩
    obtain ⟨l, hl, hxl⟩ := hC f hf w hw hb t x hx
    rw [hC' l hl U hU hag x hxl, hmeet l l₀ (hM f hf w hw hb t l hl l₀ hl₀)]

/-- **Proposition "Identification"** (fl-a 966–1069) from Lemma "Base readings", the leaves of
the tile decompositions, the readings of the leaves and of the initial letters, and the cover and
the meeting of the leaves: by strong induction on the length of the physical word. -/
theorem identificationStatement_of (hB : BaseReadingsStatement) (hL : LeafStatement)
    (hR : LeafReadingsStatement) (hLet : LetterStatement) (hC : CoverStatement)
    (hM : MeetStatement) : IdentificationStatement := by
  intro f hf
  have key : ∀ n, IdentBelow f n := by
    intro n
    induction n with
    | zero => intro u _ hu; omega
    | succ n ih =>
      intro w hw hlen t
      by_cases hb : Standard.IsBase w
      · refine ⟨?_, fun h => absurd hb h⟩
        have e := eq_replicate_three hw hb
        rw [e]
        exact (hB f hf w.length t).2.1
      · have hbelow : IdentBelow f w.length := fun u hu hul t' =>
          ih u hu (by omega) t'
        have hdet : DetAt f w t :=
          detAt_step hL hLet hC hM hf hw hb t (hR f hf w hw hb hbelow t)
        refine ⟨?_, fun _ => hdet⟩
        obtain ⟨c, hc⟩ := hdet
        exact ⟨c, hc (physGrid w t) (ambient_physGrid hw t) (fun _ _ => rfl)⟩
  intro w hw t
  exact key (w.length + 1) w hw (Nat.lt_succ_self _) t

end FLatticePaper.Section9.Ident
