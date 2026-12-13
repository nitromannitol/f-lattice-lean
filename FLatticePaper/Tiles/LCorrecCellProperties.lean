import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.CorrectedDomainsFamily

/-! # Rotations of the cells of the L-corrections

The rotational identities of a joint family imply the corresponding identities for the printed cells.
-/

namespace FLatticePaper.Tiles.LCorrecCellProperties

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily JointRot LCorrecProps JointFamilyPaper JointInduction

/-- Four counterclockwise quarter-turns return a tile to itself. -/
theorem rot_four (T : Tile) : rot (rot (rot (rot T))) = T := by
  ext x
  simp [mem_rot]

private theorem rotation_subset (o oR : PartialOdometer) (v : Site) (h : LRotation o oR v) :
    shift (rot oR.dom) (v - ((0 : ℤ), (1 : ℤ))) ⊆ o.dom := by
  obtain ⟨_, hc⟩ := h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  have hmem := (hc z hz).1
  simpa only [sub_eq_add_neg, add_assoc] using hmem

private theorem rotation_cycle_fixed (a b c d : PartialOdometer) (v₁ v₂ v₃ v₄ : Site)
    (h₁ : LRotation a b v₁) (h₂ : LRotation b c v₂)
    (h₃ : LRotation c d v₃) (h₄ : LRotation d a v₄) :
    rot a.dom = shift d.dom (-(v₄ - ((0 : ℤ), (1 : ℤ)))) ∧
    rot b.dom = shift a.dom (-(v₁ - ((0 : ℤ), (1 : ℤ)))) ∧
    rot c.dom = shift b.dom (-(v₂ - ((0 : ℤ), (1 : ℤ)))) ∧
    rot d.dom = shift c.dom (-(v₃ - ((0 : ℤ), (1 : ℤ)))) := by
  let τ₁ := v₁ - ((0 : ℤ), (1 : ℤ))
  let τ₂ := v₂ - ((0 : ℤ), (1 : ℤ))
  let τ₃ := v₃ - ((0 : ℤ), (1 : ℤ))
  let τ₄ := v₄ - ((0 : ℤ), (1 : ℤ))
  have s₁ : shift (rot b.dom) τ₁ ⊆ a.dom := rotation_subset a b v₁ h₁
  have s₂ : shift (rot c.dom) τ₂ ⊆ b.dom := rotation_subset b c v₂ h₂
  have s₃ : shift (rot d.dom) τ₃ ⊆ c.dom := rotation_subset c d v₃ h₃
  have s₄ : shift (rot a.dom) τ₄ ⊆ d.dom := rotation_subset d a v₄ h₄
  have le₁ : b.dom.card ≤ a.dom.card := by
    have h := Finset.card_le_card s₁
    rwa [JointAltV1.card_shift_rot] at h
  have le₂ : c.dom.card ≤ b.dom.card := by
    have h := Finset.card_le_card s₂
    rwa [JointAltV1.card_shift_rot] at h
  have le₃ : d.dom.card ≤ c.dom.card := by
    have h := Finset.card_le_card s₃
    rwa [JointAltV1.card_shift_rot] at h
  have le₄ : a.dom.card ≤ d.dom.card := by
    have h := Finset.card_le_card s₄
    rwa [JointAltV1.card_shift_rot] at h
  have e₁ : shift (rot b.dom) τ₁ = a.dom := Finset.eq_of_subset_of_card_le s₁ (by
    rw [JointAltV1.card_shift_rot]; omega)
  have e₂ : shift (rot c.dom) τ₂ = b.dom := Finset.eq_of_subset_of_card_le s₂ (by
    rw [JointAltV1.card_shift_rot]; omega)
  have e₃ : shift (rot d.dom) τ₃ = c.dom := Finset.eq_of_subset_of_card_le s₃ (by
    rw [JointAltV1.card_shift_rot]; omega)
  have e₄ : shift (rot a.dom) τ₄ = d.dom := Finset.eq_of_subset_of_card_le s₄ (by
    rw [JointAltV1.card_shift_rot]; omega)
  have unshift (A B : Tile) (τ : Site) (h : shift A τ = B) : A = shift B (-τ) := by
    rw [← h, shift_shift, add_neg_cancel]
    simp [shift]
  exact ⟨unshift _ _ _ e₄, unshift _ _ _ e₁, unshift _ _ _ e₂, unshift _ _ _ e₃⟩

private theorem even_odd_rotation_fixed (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (hw : EvenLDefined w) (elong : Bool) :
    (∀ plus : Bool, rot (evenLCells w plus elong) =
      shift (oddLCells (swapW w) (plus == W1Odd w) elong)
        (-(texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))))) ∧
    (∀ plus : Bool, rot (oddLCells (swapW w) plus elong) =
      shift (evenLCells w (plus != W1Odd w) elong)
        (-(texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))))) := by
  let w' := swapW w
  have hw' : OddLDefined w' := oddLDefined_swapW hw
  have hg : GoodBelow paperJointData f (w.length + 1) := fun u _ => hf u
  have hg' : GoodBelow paperJointData f (w'.length + 1) := fun u _ => hf u
  have he (p : Bool) : ((f w).lEven p elong).dom = evenLCells w p elong := by
    have h := CorrectedDomainsFamily.evenL_dom paperJointData paper_S paper_altBdry f (w ++ [Digit.one])
      (by simpa using hg) w (by simp) hw p elong
    simpa [below_of_lt] using h
  have ho (p : Bool) : ((f w').lOdd p elong).dom = oddLCells w' p elong := by
    have h := CorrectedDomainsFamily.oddL_dom paperJointData paper_S paper_altBdry f (w' ++ [Digit.one])
      (by simpa using hg') w' (by simp) hw' p elong
    simpa [below_of_lt] using h
  have r := (hf w).2.2.2.2.1
  have r' := (hf w').2.2.2.2.1
  have hs : W1Odd w' = W1Odd w := W1Odd_swapW w
  have hsw : swapW w' = w := swapW_swapW' w
  have h₁ : LRotation ((f w).lEven true elong) ((f w').lOdd (!W1Odd w) elong)
      (texV1Even ((parentsAt w).current .even)) := by
    simpa [w'] using r.1 hw true elong
  have h₃ : LRotation ((f w).lEven false elong) ((f w').lOdd (W1Odd w) elong)
      (texV1Even ((parentsAt w).current .even)) := by
    simpa [w'] using r.1 hw false elong
  have h₂ : LRotation ((f w').lOdd (!W1Odd w) elong) ((f w).lEven false elong)
      (texV1Odd ((parentsAt w').current .odd)) := by
    have h := r'.2 hw' (!W1Odd w) elong
    rw [hs, hsw] at h
    simpa using h
  have h₄ : LRotation ((f w').lOdd (W1Odd w) elong) ((f w).lEven true elong)
      (texV1Odd ((parentsAt w').current .odd)) := by
    have h := r'.2 hw' (W1Odd w) elong
    rw [hs, hsw] at h
    simpa using h
  obtain ⟨e₁, e₂, e₃, e₄⟩ := rotation_cycle_fixed _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
  rw [he, ho] at e₁ e₂ e₃ e₄
  refine ⟨?_, ?_⟩
  · intro plus
    cases plus <;> simp_all [w']
  · intro plus
    cases hW : W1Odd w <;> cases plus <;> simp_all [w']

/-- The quarter-turn of an even L-correction in the fixed child frame. -/
theorem rot_even_l_cells (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : EvenLDefined w) :
    rot (evenLCells w plus elong) =
      shift (oddLCells (swapW w) (plus == W1Odd w) elong)
        (-(texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ)))) :=
  (even_odd_rotation_fixed f hf w hw elong).1 plus

/-- The quarter-turn of an odd L-correction in the fixed child frame. -/
theorem rot_odd_l_cells (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : OddLDefined w) :
    rot (oddLCells w plus elong) =
      shift (evenLCells (swapW w) (plus != W1Odd w) elong)
        (-(texV1Even ((parentsAt (swapW w)).current .even) - ((0 : ℤ), (1 : ℤ)))) := by
  have h := (even_odd_rotation_fixed f hf (swapW w) (evenLDefined_swapW hw) elong).2 plus
  simpa only [swapW_swapW', W1Odd_swapW] using h

/-- Two quarter-turns send an even L-correction to the opposite sign with the sum of the two frame shifts. -/
theorem rot_rot_even_l_cells (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : EvenLDefined w) :
    rot (rot (evenLCells w plus elong)) =
      shift (evenLCells w (!plus) elong)
        (-(texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))) +
          mulI (-(texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))))) := by
  have h := rot_odd_l_cells f hf (swapW w) (plus == W1Odd w) elong (oddLDefined_swapW hw)
  rw [swapW_swapW', W1Odd_swapW] at h
  have hsign : ((plus == W1Odd w) != W1Odd w) = !plus := by
    cases plus <;> cases W1Odd w <;> rfl
  rw [hsign] at h
  rw [rot_even_l_cells f hf w plus elong hw, rot_shift, h, shift_shift]

/-- Opposite even L-corrections are related by the half-turn with the displayed doubled centre. -/
theorem mem_even_l_cells_half_turn (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : EvenLDefined w) (z : Site) :
    z ∈ evenLCells w plus elong ↔
      (texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ)) +
        mulI (texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))) - z) ∈
          evenLCells w (!plus) elong := by
  have h := congrArg (fun T : Tile => (-z : Site) ∈ T) (rot_rot_even_l_cells f hf w plus elong hw)
  simp only [mem_rot, mem_shift, Prod.fst_neg, Prod.snd_neg, neg_neg] at h
  have he : (-z : Site) - (-(texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))) +
      mulI (-(texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))))) =
      texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ)) +
        mulI (texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))) - z := by
    ext <;> simp [mulI] <;> ring
  rw [he] at h
  exact iff_of_eq (by simpa only [Prod.mk.eta] using h)

/-- Two quarter-turns send an odd L-correction to the opposite sign with the sum of the two frame shifts. -/
theorem rot_rot_odd_l_cells (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : OddLDefined w) :
    rot (rot (oddLCells w plus elong)) =
      shift (oddLCells w (!plus) elong)
        (-(texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ))) +
          mulI (-(texV1Even ((parentsAt (swapW w)).current .even) - ((0 : ℤ), (1 : ℤ))))) := by
  have h := rot_even_l_cells f hf (swapW w) (plus != W1Odd w) elong (evenLDefined_swapW hw)
  rw [swapW_swapW', W1Odd_swapW] at h
  have hsign : ((plus != W1Odd w) == W1Odd w) = !plus := by
    cases plus <;> cases W1Odd w <;> rfl
  rw [hsign] at h
  rw [rot_odd_l_cells f hf w plus elong hw, rot_shift, h, shift_shift]

/-- Opposite odd L-corrections are related by the half-turn with the displayed doubled centre. -/
theorem mem_odd_l_cells_half_turn (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (plus elong : Bool) (hw : OddLDefined w) (z : Site) :
    z ∈ oddLCells w plus elong ↔
      (texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ)) +
        mulI (texV1Even ((parentsAt (swapW w)).current .even) - ((0 : ℤ), (1 : ℤ))) - z) ∈
          oddLCells w (!plus) elong := by
  have h := congrArg (fun T : Tile => (-z : Site) ∈ T) (rot_rot_odd_l_cells f hf w plus elong hw)
  simp only [mem_rot, mem_shift, Prod.fst_neg, Prod.snd_neg, neg_neg] at h
  have he : (-z : Site) - (-(texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ))) +
      mulI (-(texV1Even ((parentsAt (swapW w)).current .even) - ((0 : ℤ), (1 : ℤ))))) =
      texV1Odd ((parentsAt w).current .odd) - ((0 : ℤ), (1 : ℤ)) +
        mulI (texV1Even ((parentsAt (swapW w)).current .even) - ((0 : ℤ), (1 : ℤ))) - z := by
    ext <;> simp [mulI] <;> ring
  rw [he] at h
  exact iff_of_eq (by simpa only [Prod.mk.eta] using h)

/-- The doubled centre from the two fixed-frame rotations is the centre of the even child. -/
theorem even_l_cells_centre (w : Word) :
    texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ)) +
      mulI (texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ))) =
        texV1Even ((parentsAt w).current .even) + texV2 ((parentsAt w).current .even) +
          ((1 : ℤ), (-1 : ℤ)) := by
  rw [(SeamSymm.current_swap w).2, TileHalfTurnLRot.rot_even _ (parentsAt_valid w).current_even_parity]
  ext <;> simp [texV1Even, texV2, mulI] <;> ring

/-- A joint family gives the cell-level rotation identities for every defined even L-correction. -/
theorem lCorrecRotation_of_jointFamily (f : Word → JSlice) (hf : IsJointFamily paperJointData f) : LCorrecRotation := by
  intro w hw elong
  let t₁ : Site := -(texV1Odd ((parentsAt (swapW w)).current .odd) - ((0 : ℤ), (1 : ℤ)))
  let t₂ : Site := -(texV1Even ((parentsAt w).current .even) - ((0 : ℤ), (1 : ℤ))) + mulI t₁
  have h₁ : rot (evenLCells w true elong) = shift (oddLCells (swapW w) (W1Odd w) elong) t₁ := by
    simpa [t₁] using rot_even_l_cells f hf w true elong hw
  have h₂ : rot (rot (evenLCells w true elong)) = shift (evenLCells w false elong) t₂ := by
    simpa [t₁, t₂] using rot_rot_even_l_cells f hf w true elong hw
  have h₃ : rot (evenLCells w false elong) = shift (oddLCells (swapW w) (!W1Odd w) elong) t₁ := by
    simpa [t₁] using rot_even_l_cells f hf w false elong hw
  refine ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩, ⟨t₁ + mulI t₂, ?_⟩⟩
  rw [h₂, rot_shift, h₃, shift_shift]

end FLatticePaper.Tiles.LCorrecCellProperties
