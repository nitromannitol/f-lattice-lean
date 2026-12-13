import FLatticePaper.Tiles.StackedFormD
import FLatticePaper.Tiles.JointRot

/-! # Rotation of the ordinary standard-copy offsets -/

namespace FLatticePaper.Tiles.RotationOffsets

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SurgicalWeak SiteInduction JointRot
open MixedPieces ChildGlue MixedOverlapStrings ClosedPathCycle

/-- Even-child P indices to swapped odd-child Q indices. -/
def evenPToOddQ (odd : Bool) (i : Fin 4) : Fin 4 :=
  if odd then ![1, 0, 3, 2] i else ![3, 2, 1, 0] i

/-- Even-child Q indices to swapped odd-child P indices. -/
def evenQToOddP (odd : Bool) (i : Fin 2) : Fin 2 :=
  if odd then ![1, 0] i else ![0, 1] i

/-- Odd-child Q indices to swapped even-child P indices. -/
def oddQToEvenP (odd : Bool) (i : Fin 4) : Fin 4 :=
  if odd then ![2, 3, 0, 1] i else ![0, 1, 2, 3] i

/-- Odd-child P indices to swapped even-child Q indices. -/
def oddPToEvenQ (odd : Bool) (i : Fin 2) : Fin 2 :=
  if odd then ![0, 1] i else ![1, 0] i

private theorem inv_eP (b : Bool) (i : Fin 4) : evenPToOddQ b (evenPToOddQ b i) = i := by
  cases b <;> fin_cases i <;> decide
private theorem inv_eQ (b : Bool) (i : Fin 2) : evenQToOddP b (evenQToOddP b i) = i := by
  cases b <;> fin_cases i <;> decide
private theorem inv_oQ (b : Bool) (i : Fin 4) : oddQToEvenP b (oddQToEvenP b i) = i := by
  cases b <;> fin_cases i <;> decide
private theorem inv_oP (b : Bool) (i : Fin 2) : oddPToEvenQ b (oddPToEvenQ b i) = i := by
  cases b <;> fin_cases i <;> decide

/-- Each even-child P offset turns into the indexed swapped odd-child Q offset. -/
theorem evenP_to_oddQ (w : Word) (i : Fin 4) :
    (oddQ (swapW w)).getD (evenPToOddQ (phase w == 1) i) 0 =
      mulI ((evenP w).getD i 0) + tF (parentsAt w).odd - tF ((parentsAt w).current .even) := by
  have hp : (parentsAt w).odd.Odd := (parentsAt_valid w).odd_parity
  have hq : (parentsAt w).even.Even := (parentsAt_valid w).even_parity
  have hq' : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  by_cases h : phase w = 1 <;> fin_cases i <;>
    simp [oddQ, evenP, qOffsetsOdd, pOffsetsEven, evenPToOddQ, phase_swapW, parentsAt_swapW,
      Parents.rotate, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2, tF, tV, mulI, Prod.ext_iff, h] <;> omega

/-- Each even-child Q offset turns into the indexed swapped odd-child P offset. -/
theorem evenQ_to_oddP (w : Word) (i : Fin 2) :
    (oddP (swapW w)).getD (evenQToOddP (phase w == 1) i) 0 =
      mulI ((evenQ w).getD i 0) + tF (parentsAt w).even - tF ((parentsAt w).current .even) := by
  have hp : (parentsAt w).odd.Odd := (parentsAt_valid w).odd_parity
  have hq : (parentsAt w).even.Even := (parentsAt_valid w).even_parity
  have hq' : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  by_cases h : phase w = 1 <;> fin_cases i <;>
    simp [oddP, evenQ, pOffsetsOdd, qOffsetsEven, evenQToOddP, phase_swapW, parentsAt_swapW,
      Parents.rotate, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2, tF, tV, mulI, Prod.ext_iff, h] <;> omega

/-- Each odd-child Q offset turns into the indexed swapped even-child P offset. -/
theorem oddQ_to_evenP (w : Word) (i : Fin 4) :
    (evenP (swapW w)).getD (oddQToEvenP (phase w == 1) i) 0 =
      mulI ((oddQ w).getD i 0) + tF (parentsAt w).even - tF ((parentsAt w).current .odd) := by
  have hp : (parentsAt w).odd.Odd := (parentsAt_valid w).odd_parity
  have hq : (parentsAt w).even.Even := (parentsAt_valid w).even_parity
  have hq' : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  by_cases h : phase w = 1 <;> fin_cases i <;>
    simp [evenP, oddQ, pOffsetsEven, qOffsetsOdd, oddQToEvenP, phase_swapW, parentsAt_swapW,
      Parents.rotate, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2, tF, tV, mulI, Prod.ext_iff, h] <;> omega

/-- Each odd-child P offset turns into the indexed swapped even-child Q offset. -/
theorem oddP_to_evenQ (w : Word) (i : Fin 2) :
    (evenQ (swapW w)).getD (oddPToEvenQ (phase w == 1) i) 0 =
      mulI ((oddP w).getD i 0) + tF (parentsAt w).odd - tF ((parentsAt w).current .odd) := by
  have hp : (parentsAt w).odd.Odd := (parentsAt_valid w).odd_parity
  have hq : (parentsAt w).even.Even := (parentsAt_valid w).even_parity
  have hq' : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  by_cases h : phase w = 1 <;> fin_cases i <;>
    simp [evenQ, oddP, qOffsetsEven, pOffsetsOdd, oddPToEvenQ, phase_swapW, parentsAt_swapW,
      Parents.rotate, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2, tF, tV, mulI, Prod.ext_iff, h] <;> omega

private theorem getD_mem (l : List Site) (i : ℕ) (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Every swapped odd P offset is the turn of an actual even Q offset. -/
theorem evenQ_surj_oddP (w : Word) {a' : Site} (ha : a' ∈ oddP (swapW w)) :
    ∃ b ∈ evenQ w, a' = mulI b + tF (parentsAt w).even - tF ((parentsAt w).current .even) := by
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ ha
  have hj' : j < 2 := by simpa only [oddP_length] using hj
  let i : Fin 2 := evenQToOddP (phase w == 1) ⟨j, hj'⟩
  have hi : i.val < (evenQ w).length := by rw [evenQ_length]; exact i.isLt
  refine ⟨(evenQ w).getD i 0, getD_mem _ _ hi, ?_⟩
  have h := evenQ_to_oddP w i
  dsimp [i] at h
  rw [inv_eQ] at h
  exact h

/-- Every swapped odd Q offset is the turn of an actual even P offset. -/
theorem evenP_surj_oddQ (w : Word) {b' : Site} (hb : b' ∈ oddQ (swapW w)) :
    ∃ a ∈ evenP w, b' = mulI a + tF (parentsAt w).odd - tF ((parentsAt w).current .even) := by
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  have hj' : j < 4 := by simpa only [oddQ_length] using hj
  let i : Fin 4 := evenPToOddQ (phase w == 1) ⟨j, hj'⟩
  have hi : i.val < (evenP w).length := by rw [evenP_length]; exact i.isLt
  refine ⟨(evenP w).getD i 0, getD_mem _ _ hi, ?_⟩
  have h := evenP_to_oddQ w i
  dsimp [i] at h
  rw [inv_eP] at h
  exact h

/-- Every swapped even P offset is the turn of an actual odd Q offset. -/
theorem oddQ_surj_evenP (w : Word) {a' : Site} (ha : a' ∈ evenP (swapW w)) :
    ∃ b ∈ oddQ w, a' = mulI b + tF (parentsAt w).even - tF ((parentsAt w).current .odd) := by
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ ha
  have hj' : j < 4 := by simpa only [evenP_length] using hj
  let i : Fin 4 := oddQToEvenP (phase w == 1) ⟨j, hj'⟩
  have hi : i.val < (oddQ w).length := by rw [oddQ_length]; exact i.isLt
  refine ⟨(oddQ w).getD i 0, getD_mem _ _ hi, ?_⟩
  have h := oddQ_to_evenP w i
  dsimp [i] at h
  rw [inv_oQ] at h
  exact h

/-- Every swapped even Q offset is the turn of an actual odd P offset. -/
theorem oddP_surj_evenQ (w : Word) {b' : Site} (hb : b' ∈ evenQ (swapW w)) :
    ∃ a ∈ oddP w, b' = mulI a + tF (parentsAt w).odd - tF ((parentsAt w).current .odd) := by
  obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem _ hb
  have hj' : j < 2 := by simpa only [evenQ_length] using hj
  let i : Fin 2 := oddPToEvenQ (phase w == 1) ⟨j, hj'⟩
  have hi : i.val < (oddP w).length := by rw [oddP_length]; exact i.isLt
  refine ⟨(oddP w).getD i 0, getD_mem _ _ hi, ?_⟩
  have h := oddP_to_evenQ w i
  dsimp [i] at h
  rw [inv_oP] at h
  exact h

/-- The local coordinate after inverse rotation is the normalized turned local coordinate. -/
theorem inverse_local (f child : Fraction) (a a' z' : Site)
    (ha : a' = mulI a + tF f - tF child) :
    mulI (rotR (z' + tF child) - a) - tF f = z' - a' := by
  rw [ha]
  ext <;> simp [mulI, rotR, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Inverse rotation of membership in an actual translated parent copy. -/
theorem inverse_copy_mem (f child : Fraction) (T T' : Finset Site) (a a' z' : Site)
    (hrot : rot T = shift T' (tF f)) (ha : a' = mulI a + tF f - tF child) :
    z' ∈ shift T' a' ↔ rotR (z' + tF child) ∈ shift T a := by
  have hturn (x : Site) : x ∈ T ↔ mulI x - tF f ∈ T' := by
    have hx : mulI x ∈ rot T ↔ x ∈ T := by
      rw [mem_rot]
      simp [mulI]
    rw [hrot, mem_shift] at hx
    exact hx.symm
  rw [mem_shift, mem_shift, hturn, inverse_local f child a a' z' ha]

/-- Transport any mixed local-site relation that has the indicated normalized rotation law. -/
theorem pair_transport (f g child : Fraction) (T U T' U' : Finset Site)
    (as bs as' bs' : List Site) (R S : Site → Site → Prop)
    (hrotP : rot T = shift U' (tF f)) (hrotQ : rot U = shift T' (tF g))
    (hA : ∀ a' ∈ as', ∃ b ∈ bs, a' = mulI b + tF g - tF child)
    (hB : ∀ b' ∈ bs', ∃ a ∈ as, b' = mulI a + tF f - tF child)
    (hRel : ∀ x y, R x y → S (mulI y - tF g) (mulI x - tF f))
    (hSource : ∀ a ∈ as, ∀ b ∈ bs, ∀ z, z ∈ shift T a → z ∈ shift U b → R (z-a) (z-b)) :
    ∀ a' ∈ as', ∀ b' ∈ bs', ∀ z', z' ∈ shift T' a' → z' ∈ shift U' b' → S (z'-a') (z'-b') := by
  intro a' ha' b' hb' z' hp' hq'
  obtain ⟨b, hb, eb⟩ := hA a' ha'
  obtain ⟨a, ha, ea⟩ := hB b' hb'
  let z := rotR (z' + tF child)
  have hp : z ∈ shift T a := (inverse_copy_mem f child T U' a b' z' hrotP ea).mp hq'
  have hq : z ∈ shift U b := (inverse_copy_mem g child U T' b a' z' hrotQ eb).mp hp'
  have hs := hRel (z - a) (z - b) (hSource a ha b hb z hp hq)
  have ex : mulI (z - b) - tF g = z' - a' := inverse_local g child b a' z' eb
  have ey : mulI (z - a) - tF f = z' - b' := inverse_local f child a b' z' ea
  simpa only [ex, ey] using hs

/-- The actual register words exchange and swap under the quarter-turn. -/
theorem rotated_registers (w u v : Word) (hr : regsAt w = (some u, some v)) :
    regsAt (swapW w) = (some (swapW v), some (swapW u)) := by
  rw [JointRot.regsAt_swapW, hr]
  rfl

/-- Even-child mixed pairs transport to swapped odd-child mixed pairs, for any rotating relation. -/
theorem even_pairs_to_swapped_odd (w u v : Word) (hr : regsAt w = (some u, some v))
    (R S : Site → Site → Prop)
    (hRel : ∀ x y, R x y → S (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hSource : ∀ a ∈ evenP w, ∀ b ∈ evenQ w, ∀ z,
      z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → R (z-a) (z-b)) :
    ∀ a' ∈ oddP (swapW w), ∀ b' ∈ oddQ (swapW w), ∀ z',
      z' ∈ shift (oddTile (swapW v)) a' → z' ∈ shift (evenTile (swapW u)) b' → S (z'-a') (z'-b') := by
  have hp : (parentsAt w).odd = fracOdd u := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq : (parentsAt w).even = fracEven v := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  apply pair_transport (fracOdd u) (fracEven v) ((parentsAt w).current .even)
    (oddTile u) (evenTile v) (oddTile (swapW v)) (evenTile (swapW u))
    (evenP w) (evenQ w) (oddP (swapW w)) (oddQ (swapW w)) R S
    (rot_standard_tiles u).1 (rot_standard_tiles v).2
  · intro a ha
    simpa only [hq] using evenQ_surj_oddP w ha
  · intro b hb
    simpa only [hp] using evenP_surj_oddQ w hb
  · exact hRel
  · exact hSource

/-- Odd-child mixed pairs transport to swapped even-child mixed pairs, for any rotating relation. -/
theorem odd_pairs_to_swapped_even (w u v : Word) (hr : regsAt w = (some u, some v))
    (R S : Site → Site → Prop)
    (hRel : ∀ x y, R x y → S (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hSource : ∀ a ∈ oddP w, ∀ b ∈ oddQ w, ∀ z,
      z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → R (z-a) (z-b)) :
    ∀ a' ∈ evenP (swapW w), ∀ b' ∈ evenQ (swapW w), ∀ z',
      z' ∈ shift (oddTile (swapW v)) a' → z' ∈ shift (evenTile (swapW u)) b' → S (z'-a') (z'-b') := by
  have hp : (parentsAt w).odd = fracOdd u := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq : (parentsAt w).even = fracEven v := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  apply pair_transport (fracOdd u) (fracEven v) ((parentsAt w).current .odd)
    (oddTile u) (evenTile v) (oddTile (swapW v)) (evenTile (swapW u))
    (oddP w) (oddQ w) (evenP (swapW w)) (evenQ (swapW w)) R S
    (rot_standard_tiles u).1 (rot_standard_tiles v).2
  · intro a ha
    simpa only [hq] using oddQ_surj_evenP w ha
  · intro b hb
    simpa only [hp] using oddP_surj_evenQ w hb
  · exact hRel
  · exact hSource

end FLatticePaper.Tiles.RotationOffsets
