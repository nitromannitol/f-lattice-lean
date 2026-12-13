import FLatticePaper.Plane.Recurrence
import FLatticePaper.Plane.RecurrenceRotation

/-! The recurrence criterion of Section 9: a field with binary heights is recurrent exactly when
no nonempty finite set is forbidden, together with a finite comparison principle and the
invariance of these notions under half turns, quarter turns and even translations. -/

namespace FLatticePaper.Section9

/-- The height `s_f = 1 + Δf` of a field at a site. -/
def height (f : Field) (z : Site) : ℤ := laplacian f z + 1

/-- The heights of `f` are binary: `s_f ∈ {0, 1}` everywhere. -/
def BinaryHeight (f : Field) : Prop := ∀ z, height f z = 0 ∨ height f z = 1

/-- (9.1): a finite set `H` is forbidden for `f` when every site of `H` has more inputs in `H` than its height. -/
def Forbidden (f : Field) (H : Finset Site) : Prop := ∀ z ∈ H, height f z < incomingDegree H z

/-- No nonempty finite set is forbidden for `f`. -/
def NoForbidden (f : Field) : Prop := ∀ H : Finset Site, H.Nonempty → ¬ Forbidden f H

theorem noForbidden_iff_allowed (f : Field) :
    NoForbidden f ↔ ∀ H : Finset Site, H.Nonempty → Allowed (height f) H := by
  unfold NoForbidden Forbidden Allowed
  refine forall_congr' fun H => forall_congr' fun _ => ?_
  push Not
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩

theorem BinaryHeight.superharmonic {f : Field} (h : BinaryHeight f) : Superharmonic f := by
  intro z
  have := h z
  unfold height at this
  omega

theorem recurrent_of_noForbidden {f : Field} (h : NoForbidden f) : Recurrent f :=
  recurrent_of_allowed ((noForbidden_iff_allowed f).1 h)

theorem noForbidden_of_recurrent {f : Field} (hs : Superharmonic f) (hr : Recurrent f) :
    NoForbidden f :=
  (noForbidden_iff_allowed f).2 (hr.allowed hs)

/-- For a field with binary heights, recurrence is the absence of a nonempty finite forbidden set. -/
theorem recurrent_iff_noForbidden {f : Field} (hb : BinaryHeight f) : Recurrent f ↔ NoForbidden f :=
  ⟨noForbidden_of_recurrent hb.superharmonic, recurrent_of_noForbidden⟩

private theorem incomingDegree_split (H : Finset Site) (S : Set Site) [DecidablePred (· ∈ S)]
    (z : Site) :
    incomingDegree H z = incomingDegree (H.filter (· ∈ S)) z +
      incomingDegree (H.filter (· ∉ S)) z := by
  unfold incomingDegree
  simp only [Finset.mem_filter]
  by_cases h1 : incomingNeg z ∈ H <;> by_cases h2 : incomingPos z ∈ H <;>
    by_cases h3 : incomingNeg z ∈ S <;> by_cases h4 : incomingPos z ∈ S <;> simp [h1, h2, h3, h4]

open Classical in
/-- **Finite comparison.** Let `g` have no forbidden set and `H` be forbidden for `f`. If every site `z` of `H` in `S`
has at most `s_f(z) - s_g(z)` inputs in `H \ S`, then `H` misses `S`. -/
theorem vacant_of_cut {f g : Field} (hg : NoForbidden g) {H : Finset Site} (hH : Forbidden f H)
    (S : Set Site)
    (hcut : ∀ z ∈ H, z ∈ S → incomingDegree (H.filter (· ∉ S)) z ≤ height f z - height g z) :
    ∀ z ∈ H, z ∉ S := by
  intro z0 hz0 hz0S
  have hne : (H.filter (· ∈ S)).Nonempty := ⟨z0, Finset.mem_filter.2 ⟨hz0, hz0S⟩⟩
  have hnf := hg _ hne
  unfold Forbidden at hnf
  push Not at hnf
  obtain ⟨z, hz, hle⟩ := hnf
  obtain ⟨hzH, hzS⟩ := Finset.mem_filter.1 hz
  have h1 := hcut z hzH hzS
  have h2 := hH z hzH
  have h3 := incomingDegree_split H S z
  omega

/-- A site of height one in a forbidden set has both inputs in it. -/
theorem Forbidden.inputs_mem_of_height_one {f : Field} {H : Finset Site} (hH : Forbidden f H)
    {z : Site} (hz : z ∈ H) (h1 : height f z = 1) : incomingNeg z ∈ H ∧ incomingPos z ∈ H := by
  have h := hH z hz
  unfold incomingDegree at h
  by_contra hn
  rw [not_and_or] at hn
  rcases hn with hn | hn <;> split_ifs at h <;> simp_all

/-- A site of height zero in a forbidden set has an input in it. -/
theorem Forbidden.input_mem_of_height_zero {f : Field} {H : Finset Site} (hH : Forbidden f H)
    {z : Site} (hz : z ∈ H) (h0 : height f z = 0) : incomingNeg z ∈ H ∨ incomingPos z ∈ H := by
  have h := hH z hz
  unfold incomingDegree at h
  by_contra hn
  rw [not_or] at hn
  simp [hn.1, hn.2] at h
  omega

/-- Adding a harmonic field does not change the heights. -/
theorem height_add_harmonic (f c : Field) (hc : Harmonic c) :
    height (fun z => f z + c z) = height f := by
  funext z
  have := hc z
  unfold height laplacian at *
  dsimp only
  omega

/-! Transport along an equivalence of the sites. -/

private theorem binaryHeight_transfer {f F : Field} (e : Site ≃ Site)
    (hh : ∀ z, height F z = height f (e z)) (hf : BinaryHeight f) : BinaryHeight F := by
  intro z
  rw [hh]
  exact hf _

private theorem noForbidden_transfer {f F : Field} (e : Site ≃ Site)
    (hh : ∀ z, height F z = height f (e z))
    (hd : ∀ (H : Finset Site) (z : Site),
      incomingDegree (H.map e.toEmbedding) (e z) = incomingDegree H z)
    (hf : NoForbidden f) : NoForbidden F := by
  intro H hne hforb
  refine hf (H.map e.toEmbedding) hne.map ?_
  intro w hw
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hw
  have := hforb z hz
  rw [hh, ← hd] at this
  exact this

/-! Half turns. -/

private def halfTurnEquiv (D : Site) : Site ≃ Site where
  toFun z := D - z
  invFun z := D - z
  left_inv z := sub_sub_cancel D z
  right_inv z := sub_sub_cancel D z

private theorem halfTurn_neg {D : Site} (hD : EvenSite D) (z : Site) :
    incomingNeg (D - z) = D - incomingPos z := by
  unfold EvenSite at hD
  by_cases h : EvenSite z
  · have h' : EvenSite (D - z) := by unfold EvenSite at h ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    simp only [incomingNeg, incomingPos, if_pos h, if_pos h']
    exact Prod.ext (by simp; omega) (by simp)
  · have h' : ¬ EvenSite (D - z) := by unfold EvenSite at h ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    simp only [incomingNeg, incomingPos, if_neg h, if_neg h']
    exact Prod.ext (by simp) (by simp; omega)

private theorem halfTurn_pos {D : Site} (hD : EvenSite D) (z : Site) :
    incomingPos (D - z) = D - incomingNeg z := by
  unfold EvenSite at hD
  by_cases h : EvenSite z
  · have h' : EvenSite (D - z) := by unfold EvenSite at h ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    simp only [incomingNeg, incomingPos, if_pos h, if_pos h']
    exact Prod.ext (by simp; omega) (by simp)
  · have h' : ¬ EvenSite (D - z) := by unfold EvenSite at h ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    simp only [incomingNeg, incomingPos, if_neg h, if_neg h']
    exact Prod.ext (by simp) (by simp; omega)

/-- Half turn `z ↦ D - z` about `D/2` with `D` even, plus a harmonic correction. -/
theorem height_halfTurn (f c : Field) (D : Site) (hD : EvenSite D) (hc : Harmonic c) (z : Site) :
    height (fun y => f (D - y) + c y) z = height f (D - z) := by
  have h := hc z
  unfold height laplacian at *
  simp only [halfTurn_neg hD, halfTurn_pos hD]
  omega

private theorem halfTurn_degree {D : Site} (hD : EvenSite D) (H : Finset Site) (z : Site) :
    incomingDegree (H.map (halfTurnEquiv D).toEmbedding) (D - z) = incomingDegree H z := by
  have hmem (w : Site) : D - w ∈ H.map (halfTurnEquiv D).toEmbedding ↔ w ∈ H :=
    Finset.mem_map' (halfTurnEquiv D).toEmbedding
  have e1 : incomingNeg (D - z) = D - incomingPos z := halfTurn_neg hD z
  have e2 : incomingPos (D - z) = D - incomingNeg z := halfTurn_pos hD z
  unfold incomingDegree
  simp only [e1, e2, hmem]
  exact Int.add_comm ..

theorem BinaryHeight.halfTurn {f : Field} (hf : BinaryHeight f) (c : Field) (D : Site)
    (hD : EvenSite D) (hc : Harmonic c) : BinaryHeight (fun y => f (D - y) + c y) :=
  binaryHeight_transfer (halfTurnEquiv D) (height_halfTurn f c D hD hc) hf

theorem NoForbidden.halfTurn {f : Field} (hf : NoForbidden f) (c : Field) (D : Site)
    (hD : EvenSite D) (hc : Harmonic c) : NoForbidden (fun y => f (D - y) + c y) :=
  noForbidden_transfer (halfTurnEquiv D) (height_halfTurn f c D hD hc)
    (fun H z => halfTurn_degree hD H z) hf

/-! Quarter turns. -/

private theorem height_quarterTurn (f c : Field) (direction : QuarterTurn) (offset : Site)
    (hoffset : ¬ EvenSite offset) (hc : Harmonic c) (z : Site) :
    height (fun y => f (direction.mapSite offset y) + c y) z =
      height f (direction.mapSite offset z) := by
  unfold height
  rw [laplacian_quarterTurn_add_harmonic direction offset hoffset f c hc z]

/-- Quarter turn with an odd offset, plus a harmonic correction (the plane rotation of Section 9). -/
theorem BinaryHeight.quarterTurn {f : Field} (hf : BinaryHeight f) (direction : QuarterTurn)
    (offset : Site) (hoffset : ¬ EvenSite offset) (c : Field) (hc : Harmonic c) :
    BinaryHeight (fun y => f (direction.mapSite offset y) + c y) :=
  binaryHeight_transfer (direction.siteEquiv offset)
    (height_quarterTurn f c direction offset hoffset hc) hf

theorem NoForbidden.quarterTurn {f : Field} (hf : NoForbidden f) (direction : QuarterTurn)
    (offset : Site) (hoffset : ¬ EvenSite offset) (c : Field) (hc : Harmonic c) :
    NoForbidden (fun y => f (direction.mapSite offset y) + c y) :=
  noForbidden_transfer (direction.siteEquiv offset)
    (height_quarterTurn f c direction offset hoffset hc)
    (fun H z => direction.incomingDegree_map offset hoffset H z) hf

/-! Even translations. -/

private def translateEquiv (v : Site) : Site ≃ Site where
  toFun z := z + v
  invFun z := z - v
  left_inv z := add_sub_cancel_right z v
  right_inv z := sub_add_cancel z v

private theorem translate_neg {v : Site} (hv : EvenSite v) (z : Site) :
    incomingNeg (z + v) = incomingNeg z + v := by
  unfold EvenSite at hv
  by_cases h : EvenSite z
  · have h' : EvenSite (z + v) := by unfold EvenSite at h ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
    simp only [incomingNeg, if_pos h, if_pos h']
    exact Prod.ext (by simp; omega) (by simp)
  · have h' : ¬ EvenSite (z + v) := by unfold EvenSite at h ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
    simp only [incomingNeg, if_neg h, if_neg h']
    exact Prod.ext (by simp) (by simp; omega)

private theorem translate_pos {v : Site} (hv : EvenSite v) (z : Site) :
    incomingPos (z + v) = incomingPos z + v := by
  unfold EvenSite at hv
  by_cases h : EvenSite z
  · have h' : EvenSite (z + v) := by unfold EvenSite at h ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
    simp only [incomingPos, if_pos h, if_pos h']
    exact Prod.ext (by simp; omega) (by simp)
  · have h' : ¬ EvenSite (z + v) := by unfold EvenSite at h ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
    simp only [incomingPos, if_neg h, if_neg h']
    exact Prod.ext (by simp) (by simp; omega)

private theorem height_translate (f c : Field) (v : Site) (hv : EvenSite v) (hc : Harmonic c)
    (z : Site) : height (fun y => f (y + v) + c y) z = height f (z + v) := by
  have h := hc z
  unfold height laplacian at *
  simp only [translate_neg hv, translate_pos hv]
  omega

private theorem translate_degree {v : Site} (hv : EvenSite v) (H : Finset Site) (z : Site) :
    incomingDegree (H.map (translateEquiv v).toEmbedding) (z + v) = incomingDegree H z := by
  have hmem (w : Site) : w + v ∈ H.map (translateEquiv v).toEmbedding ↔ w ∈ H :=
    Finset.mem_map' (translateEquiv v).toEmbedding
  unfold incomingDegree
  simp only [translate_neg hv, translate_pos hv, hmem]

/-- Translation by an even vector, plus a harmonic correction. -/
theorem BinaryHeight.translate {f : Field} (hf : BinaryHeight f) (v : Site) (hv : EvenSite v)
    (c : Field) (hc : Harmonic c) : BinaryHeight (fun y => f (y + v) + c y) :=
  binaryHeight_transfer (translateEquiv v) (height_translate f c v hv hc) hf

theorem NoForbidden.translate {f : Field} (hf : NoForbidden f) (v : Site) (hv : EvenSite v)
    (c : Field) (hc : Harmonic c) : NoForbidden (fun y => f (y + v) + c y) :=
  noForbidden_transfer (translateEquiv v) (height_translate f c v hv hc)
    (fun H z => translate_degree hv H z) hf

end FLatticePaper.Section9
