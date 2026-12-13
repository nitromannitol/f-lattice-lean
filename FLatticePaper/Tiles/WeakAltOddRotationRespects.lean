import FLatticePaper.Tiles.JointAltV1
import FLatticePaper.Tiles.ClosedPathAlt
import FLatticePaper.Tiles.WeakAltSelectedRespects
import FLatticePaper.Tiles.WeakAltOddSelectedRespects
import FLatticePaper.Tiles.WeakAltTwoParityMarkRotation
import FLatticePaper.Tiles.TileCompatRotation

/-! # Rotation of selected odd alternate sides

Transport the marked sides and parent fields through the quarter-turn. -/

namespace FLatticePaper.Tiles

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily
open JointRot (RawRot rotR hHalf dotS_add dotS_mulI h0_sub)
open Standard (swapW)
open ClosedPathAlt

/-- The ordinary index of the even copy corresponding to the odd copy at the
swapped word. -/
def weakAltTurnIndex (w : Word) (j : ℕ) : ℕ :=
  (if W1Odd w then [1, 0, 3, 2, 5, 4] else [2, 3, 0, 1, 4, 5]).getD j 0

/-- The offset in the ordinary six-copy order, with doubled copies first. -/
def weakAltCopyOffset (doubled plain : List Site) (j : ℕ) : Site :=
  if j < 4 then doubled.getD j 0 else plain.getD (j - 4) 0

/-- The charts, offsets and affine factors for each weak copy under the
quarter-turn. -/
theorem weak_alt_turn_placements (w : Word) (j : ℕ) (hj : j < 6) :
    let r := swapW w
    let i := weakAltTurnIndex w j
    let e := weakAltCopyOffset (altEvenD w) (altEvenR w) i
    let o := weakAltCopyOffset (altOddD r) (altOddR r) j
    let c := (altCf w false).1
    let γ := (altCf w false).2
    let cr := (if j < 4 then vQ1 w else vP1 w) - ((0 : ℤ), (1 : ℤ))
    (i < 4 ↔ j < 4) ∧
      e = mulI o + c - cr ∧ EvenSite o ∧
      (altOddAff r).getD j 0 = rotR ((altEvenAff w).getD i 0) + hHalf o + γ := by
  dsimp only
  obtain ⟨-, -, -, -, e5, e6⟩ := JointRot.vecs_swapW w
  have hp : ((parentsAt w).odd.num + (parentsAt w).odd.den) % 2 = 1 :=
    (parentsAt_valid w).odd_parity
  have hq : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 :=
    (parentsAt_valid w).even_parity
  by_cases hph : phase w = 1 <;> interval_cases j <;>
    simp [weakAltTurnIndex, weakAltCopyOffset, altEvenD, altEvenR, altEvenAff, altOddD, altOddR,
      altOddAff, shiftP, shiftQ, affS, cofW, cafW, SurgicalAlt.altP0Coeff, SurgicalAlt.altQ0Coeff,
      SurgicalDict.altShifts, SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine,
      altCf, W1Odd, Standard.phase_swapW, hph] <;>
    (try simp only [e5, e6]) <;>
    simp [vP1, vP2, vQ1, aP2, texV1Odd, texV1Even, texV2, offsetA,
      EvenSite, mulI, rotR, hHalf] <;>
    first | omega | (repeat' constructor <;> try omega)
  all_goals ext <;> simp <;> omega

/-- The raw pullback of the field on one placed parent agrees up to a constant
with the placed rotated parent. The input field only needs to match on the
sites used in the pullback. -/
theorem weak_alt_pullback_piece (p pR : PartialOdometer) (g : Field)
    (e o c cr a ar γ : Site) (b : ℤ)
    (hpar : RawRot p pR cr 0)
    (hoff : e = mulI o + c - cr)
    (heven : EvenSite o)
    (haff : ar = rotR a + hHalf o + γ) :
    ∃ d : ℤ, ∀ x, x - o ∈ pR.dom →
      (g (mulI x + c) = p.val (mulI x + c - e) + dotS a (mulI x + c) + b) →
      g (mulI x + c) - h0 x + dotS γ x =
        pR.val (x - o) + dotS ar x + d := by
  obtain ⟨k, hk⟩ := hpar
  refine ⟨b + dotS a c - k - dotS (hHalf o) o + centeredQuarterTurnCorrection o, ?_⟩
  intro x hx hval
  obtain ⟨_, hparent⟩ := hk (x - o) hx
  have he : mulI x + c - e = mulI (x - o) + cr := by
    have hlin : mulI x = mulI (x - o) + mulI o := by
      ext <;> simp [mulI]
      all_goals ring
    rw [hlin, hoff]
    abel
  have hshift := h0_sub x o heven
  rw [hval, he, haff, dotS_add, dotS_mulI]
  simp only [dotS_add] at *
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hparent
  simp only [dotS, Prod.fst_add, Prod.snd_add] at hparent hshift ⊢
  linarith

end FLatticePaper.Tiles

namespace FLatticePaper.Tiles.WeakAltOddRotationRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open WeakAltRotatedSideSites WeakAltTwoParityMarkRotation
open WeakAltCoherentHalfTurn WeakAltReflectedUse
open SurgicalWeak (regsAt)
open Standard (swapW IsBase)
open StandardClause (fracOdd fracEven)
open SiteStrings (hWordOf vWordOf)
open JointRot (RawRot)

/-- The quarter-turn of a translated local chart agrees with the physical chart. -/
theorem turn_add_offset (x o c cr e : Site) (he : e = mulI o + c - cr) :
    mulI x + c = (mulI (x - o) + cr) + e := by
  rw [he]
  ext <;> simp [mulI] <;> ring

/-- Shift a marked horizontal string by its physical offset. -/
theorem hString_mem_add (s : BinaryWord) (a e y : Site)
    (hy : y ∈ placedSites (hStringAt s a)) :
    y + e ∈ placedSites (hStringAt s (a + e)) := by
  rw [← GlueChain.hStringAt_shift, GlueRespectsAll.ps_map_shift]
  exact List.mem_map.2 ⟨y, hy, rfl⟩

/-- Shift a reversed marked horizontal string by its physical offset. -/
theorem hRevString_mem_add (s : BinaryWord) (a e y : Site)
    (hy : y ∈ placedSites (hRevStringAt s a)) :
    y + e ∈ placedSites (hRevStringAt s (a + e)) := by
  rw [← GlueChain.hRevStringAt_shift, GlueRespectsAll.ps_map_shift]
  exact List.mem_map.2 ⟨y, hy, rfl⟩

/-- A translated reversed odd vertical block rotates to the even forward block. -/
theorem even_reverse_sites (u : Word) (o e c x : Site)
    (he : e = mulI o + c - (texV1Even (fracEven u) - (0, 1)))
    (hx : x ∈ placedSites (vRevStringAt (vWordOf (swapW u) false).reverse o)) :
    mulI x + c ∈ placedSites (hStringAt (hWordOf u true) e) := by
  have hlocal := GlueColumns.shift_vRev (vWordOf (swapW u) false).reverse o 0 o x
    (by simp) hx
  have hm := even_reverse_vertical_rotates_to_forward_horizontal u (x - o) hlocal
  have hs := hString_mem_add (hWordOf u true) 0 e (registerTurn u (x - o)) hm
  rw [turn_add_offset x o c _ e he]
  simpa [registerTurn, ← add_sub_assoc] using hs

/-- A translated forward odd vertical block rotates to the even reversed block. -/
theorem even_forward_sites (u : Word) (o e c x : Site)
    (he : e = mulI o + c - (texV1Even (fracEven u) - (0, 1)))
    (hx : x ∈ placedSites (vStringAt (vWordOf (swapW u) false)
      (texV1Odd (fracOdd (swapW u)) - (1, 1) + o))) :
    mulI x + c ∈ placedSites (hRevStringAt (hWordOf u true).reverse
      (texV2 (fracEven u) + (1, -2) + e)) := by
  have hlocal := GlueColumns.shift_vFwd (vWordOf (swapW u) false) o
    (texV1Odd (fracOdd (swapW u)) - (1, 1))
    (texV1Odd (fracOdd (swapW u)) - (1, 1) + o) x (by abel) hx
  have ha : lastPosOf (hStringAt (hWordOf (swapW u) false) 0) =
      texV1Odd (fracOdd (swapW u)) - (1, 1) := by
    change lastPosOf (hStringAt (hWordOf (swapW u) false) (0, 0)) = _
    exact StdCornerAnchors.stdAnchorX_odd _
  have hm := even_forward_vertical_rotates_to_reverse_horizontal u (x - o)
    (by simpa only [ha] using hlocal)
  have hs := hRevString_mem_add (hWordOf u true).reverse
    (lastPosOf (vRevStringAt (vWordOf u true).reverse 0)) e (registerTurn u (x - o)) hm
  rw [turn_add_offset x o c _ e he]
  simpa [registerTurn, StdCornerAnchors.stdAnchorY_even, ← add_sub_assoc] using hs

/-- A translated reversed even vertical block rotates to the odd forward block. -/
theorem odd_reverse_sites (u : Word) (o e c x : Site)
    (he : e = mulI o + c - (texV1Odd (fracOdd u) - (0, 1)))
    (hx : x ∈ placedSites (vRevStringAt (vWordOf (swapW u) true).reverse o)) :
    mulI x + c ∈ placedSites (hStringAt (hWordOf u false) e) := by
  have hlocal := GlueColumns.shift_vRev (vWordOf (swapW u) true).reverse o 0 o x
    (by simp) hx
  have hm := odd_reverse_vertical_rotates_to_forward_horizontal u (x - o) hlocal
  have hs := hString_mem_add (hWordOf u false) 0 e (oddRegisterTurn u (x - o)) hm
  rw [turn_add_offset x o c _ e he]
  simpa [oddRegisterTurn, ← add_sub_assoc] using hs

/-- A translated forward even vertical block rotates to the odd reversed block. -/
theorem odd_forward_sites (u : Word) (o e c x : Site)
    (he : e = mulI o + c - (texV1Odd (fracOdd u) - (0, 1)))
    (hx : x ∈ placedSites (vStringAt (vWordOf (swapW u) true)
      (texV1Even (fracEven (swapW u)) - (1, 1) + o))) :
    mulI x + c ∈ placedSites (hRevStringAt (hWordOf u false).reverse
      (texV2 (fracOdd u) + (1, -2) + e)) := by
  have hlocal := GlueColumns.shift_vFwd (vWordOf (swapW u) true) o
    (texV1Even (fracEven (swapW u)) - (1, 1))
    (texV1Even (fracEven (swapW u)) - (1, 1) + o) x (by abel) hx
  have ha : lastPosOf (hStringAt (hWordOf (swapW u) true) 0) =
      texV1Even (fracEven (swapW u)) - (1, 1) := by
    change lastPosOf (hStringAt (hWordOf (swapW u) true) (0, 0)) = _
    exact StdCornerAnchors.stdAnchorX_even _
  have hm := odd_forward_vertical_rotates_to_reverse_horizontal u (x - o)
    (by simpa only [ha] using hlocal)
  have hs := hRevString_mem_add (hWordOf u false).reverse
    (lastPosOf (vRevStringAt (vWordOf u false).reverse 0)) e (oddRegisterTurn u (x - o)) hm
  rw [turn_add_offset x o c _ e he]
  simpa [oddRegisterTurn, StdCornerAnchors.stdAnchorY_odd, ← add_sub_assoc] using hs

/-- The register rotation uses the actual lower-family parents. -/
theorem paper_parent_rotations (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length) (hn : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2)) :
    RawRot (f u1).tOdd (f (swapW u1)).tEven (vP1 w - (0, 1)) 0 ∧
    RawRot (f u2).tEven (f (swapW u2)).tOdd (vQ1 w - (0, 1)) 0 := by
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hs1 : (swapW u1).length < w.length := by simpa [JointRot.length_swapW] using hl1
  have hs2 : (swapW u2).length < w.length := by simpa [JointRot.length_swapW] using hl2
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have hs1r : (regsAt (swapW w)).2 = some (swapW u1) := by rw [JointRot.regsAt_swapW, hr]; rfl
  have hs2r : (regsAt (swapW w)).1 = some (swapW u2) := by rw [JointRot.regsAt_swapW, hr]; rfl
  have h := TileCompatRotation.parent_rotations paperJointData paper_S paper_altBase f w hg hn
  simpa only [hr1, hr2, hs1r, hs2r, SurgicalWeak.regOdo, TileCompatRotation.O,
    TileCompatRotation.E, JointRot.below_of_lt f w u1 hl1, JointRot.below_of_lt f w u2 hl2,
    JointRot.below_of_lt f w (swapW u1) hs1, JointRot.below_of_lt f w (swapW u2) hs2] using h

end FLatticePaper.Tiles.WeakAltOddRotationRespects

namespace FLatticePaper.Tiles.WeakAltOddRotationRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open WeakAltCoherentHalfTurn WeakAltReflectedUse WeakAltOddSelectedRespects
open Standard (swapW)
open JointRot (RawRot)

/-- The raw quarter-turn pullback with the paper's affine correction. -/
def rotatedField (w : Word) (g : Site → ℤ) (x : Site) : ℤ :=
  g (mulI x + (altCf w false).1) - h0 x + dotS (altCf w false).2 x

/-- Every ordinary odd copy receives one constant from its actual parent rotation. -/
theorem rotated_copy_constants (w : Word) (P Q PR QR : PartialOdometer)
    (g : Site → ℤ) (κ : ℕ → ℤ)
    (hp : RawRot P QR (vP1 w - (0, 1)) 0)
    (hq : RawRot Q PR (vQ1 w - (0, 1)) 0) :
    ∃ κR : ℕ → ℤ, ∀ j, j < 6 → ∀ x,
      x - oddOffset (swapW w) j ∈ (if j < 4 then PR else QR).dom →
      g (mulI x + (altCf w false).1) =
        placedField w P Q κ (weakAltTurnIndex w j) (mulI x + (altCf w false).1) →
      rotatedField w g x = oddField (swapW w) PR QR κR j x := by
  classical
  have hex (j : ℕ) : ∃ d : ℤ, j < 6 → ∀ x,
      x - oddOffset (swapW w) j ∈ (if j < 4 then PR else QR).dom →
      g (mulI x + (altCf w false).1) =
        placedField w P Q κ (weakAltTurnIndex w j) (mulI x + (altCf w false).1) →
      rotatedField w g x = oddField (swapW w) PR QR (fun _ => d) j x := by
    by_cases hj : j < 6
    · obtain ⟨hidx, hoff, heven, haff⟩ := weak_alt_turn_placements w j hj
      have hrot : RawRot (if j < 4 then Q else P) (if j < 4 then PR else QR)
          ((if j < 4 then vQ1 w else vP1 w) - (0, 1)) 0 := by
        split_ifs <;> assumption
      obtain ⟨d, hd⟩ := weak_alt_pullback_piece (if j < 4 then Q else P)
        (if j < 4 then PR else QR) g
        (weakAltCopyOffset (altEvenD w) (altEvenR w) (weakAltTurnIndex w j))
        (weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j)
        (altCf w false).1 ((if j < 4 then vQ1 w else vP1 w) - (0, 1))
        ((altEvenAff w).getD (weakAltTurnIndex w j) 0)
        ((altOddAff (swapW w)).getD j 0) (altCf w false).2
        (κ (weakAltTurnIndex w j)) hrot hoff heven haff
      refine ⟨d, fun _ x hx hv => ?_⟩
      have hx' : x - weakAltCopyOffset (altOddD (swapW w)) (altOddR (swapW w)) j ∈
          (if j < 4 then PR else QR).dom := by
        simpa [oddOffset, weakAltCopyOffset] using hx
      have hv' : g (mulI x + (altCf w false).1) =
          (if j < 4 then Q else P).val
            (mulI x + (altCf w false).1 -
              weakAltCopyOffset (altEvenD w) (altEvenR w) (weakAltTurnIndex w j)) +
            dotS ((altEvenAff w).getD (weakAltTurnIndex w j) 0)
              (mulI x + (altCf w false).1) + κ (weakAltTurnIndex w j) := by
        rw [hv]
        by_cases hj4 : j < 4
        · have hi4 : weakAltTurnIndex w j < 4 := hidx.mpr hj4
          simp [placedField, placedAltEven, weakAltCopyOffset, hj4, hi4, dotS, ClosedPathSum.dot2]
        · have hi4 : ¬ weakAltTurnIndex w j < 4 := fun h => hj4 (hidx.mp h)
          simp [placedField, placedAltEven, weakAltCopyOffset, hj4, hi4, dotS, ClosedPathSum.dot2]
      have hout := hd x hx' hv'
      by_cases hj4 : j < 4
      · simpa [rotatedField, oddField, placedAltOdd, weakAltCopyOffset, hj4, dotS,
          ClosedPathSum.dot2] using hout
      · simpa [rotatedField, oddField, placedAltOdd, weakAltCopyOffset, hj4, dotS,
          ClosedPathSum.dot2] using hout
    · exact ⟨0, fun h => False.elim (hj h)⟩
  choose κR hκR using hex
  refine ⟨κR, ?_⟩
  intro j hj x hx hv
  have hh := hκR j hj x hx hv
  simpa [oddField] using hh

end FLatticePaper.Tiles.WeakAltOddRotationRespects

namespace FLatticePaper.Tiles.WeakAltOddRotationRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open WeakAltCoherentHalfTurn WeakAltReflectedUse AltCorrectedNodeEven
open SurgicalWeak (regsAt)
open SurgicalAlt (RespectsHalfV altRevVAnchor)
open Standard (swapW IsBase)
open SiteStrings (vWordOf)

/-- The selected odd block in its ordinary copy index. -/
def oddSelectedBlock (w u1 u2 : Word) (j : ℕ) : Set Site :=
  if phase w = 1 then
    if j = 1 then WeakAltOddSelectedRespects.pReverse (swapW w) (swapW u2) j
    else if j = 2 then WeakAltOddSelectedRespects.pForward (swapW w) (swapW u2) j
    else if j = 4 then WeakAltOddSelectedRespects.qForward (swapW w) (swapW u1) j
    else WeakAltOddSelectedRespects.qReverse (swapW w) (swapW u1) j
  else
    if j = 1 then WeakAltOddSelectedRespects.pForward (swapW w) (swapW u2) j
    else if j = 2 then WeakAltOddSelectedRespects.pReverse (swapW w) (swapW u2) j
    else if j = 4 then WeakAltOddSelectedRespects.qReverse (swapW w) (swapW u1) j
    else WeakAltOddSelectedRespects.qForward (swapW w) (swapW u1) j

/-- The kept-copy index corresponding to a selected odd block. -/
def selectedKeptIndex (w : Word) (j : ℕ) : ℕ :=
  if phase w = 1 then
    if j = 1 then 0 else if j = 2 then 2 else if j = 4 then 5 else 4
  else
    if j = 1 then 2 else if j = 2 then 0 else if j = 4 then 4 else 5

/-- The even selected horizontal block corresponding to a kept-copy index. -/
def evenSelectedBlock (w u1 u2 : Word) (k : ℕ) : Set Site :=
  if k = 0 then WeakAltSelectedRespects.qForward w u2
  else if k = 2 then WeakAltSelectedRespects.qReverse w u2
  else if k = 4 then WeakAltSelectedRespects.pForward w u1
  else WeakAltSelectedRespects.pReverse w u1

/-- The four selected block transports, including membership in the rotated parent. -/
def SelectedSiteTransport (f : Word → JSlice) (w u1 u2 : Word) : Prop :=
  ∀ j, (j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) → ∀ x ∈ oddSelectedBlock w u1 u2 j,
    x - WeakAltOddSelectedRespects.oddOffset (swapW w) j ∈
        (if j < 4 then (f (swapW u2)).tOdd else (f (swapW u1)).tEven).dom ∧
    mulI x + (altCf w false).1 ∈ evenSelectedBlock w u1 u2 (selectedKeptIndex w j)

/-- The selected index chart agrees with the ordinary six-copy permutation. -/
theorem selected_index_chart (w : Word) (j : ℕ)
    (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) :
    weakAltTurnIndex w j = evenCopyIdx (selectedKeptIndex w j) := by
  by_cases hph : phase w = 1 <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    simp [weakAltTurnIndex, W1Odd, selectedKeptIndex, evenCopyIdx, hph]

/-- A selected even value is the value on its corresponding kept copy. -/
theorem selected_even_value (w u1 u2 : Word) (P Q : PartialOdometer)
    (κ : ℕ → ℤ) (g : Site → ℤ)
    (hsel : WeakAltSelectedRespects.SelectedValues w u1 u2 P Q κ g)
    (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) (x : Site)
    (hx : x ∈ evenSelectedBlock w u1 u2 (selectedKeptIndex w j)) :
    g x = keptField w P Q κ (selectedKeptIndex w j) x := by
  obtain ⟨h0, h4, h2, h5⟩ := hsel
  by_cases hph : phase w = 1 <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    simp [selectedKeptIndex, evenSelectedBlock, hph] at hx ⊢ <;>
    first | exact h0 x hx | exact h4 x hx | exact h2 x hx | exact h5 x hx

/-- The four transported sites give the selected odd-copy values with one constant function. -/
theorem selectedOddValues_of_transport (f : Word → JSlice) (w u1 u2 : Word)
    (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hn : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2))
    (hsel : WeakAltSelectedRespects.SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g)
    (hsite : SelectedSiteTransport f w u1 u2) :
    ∃ κR, WeakAltOddSelectedRespects.SelectedOddValues (swapW w) (swapW u2) (swapW u1)
      (f (swapW u2)).tOdd (f (swapW u1)).tEven κR (rotatedField w g) := by
  obtain ⟨hp, hq⟩ := paper_parent_rotations f w u1 u2 hg hn hr
  obtain ⟨κR, hκR⟩ := rotated_copy_constants w (f u1).tOdd (f u2).tEven
    (f (swapW u2)).tOdd (f (swapW u1)).tEven g κ hp hq
  have hall (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5) :
      ∀ x ∈ oddSelectedBlock w u1 u2 j,
        rotatedField w g x = WeakAltOddSelectedRespects.oddField (swapW w)
          (f (swapW u2)).tOdd (f (swapW u1)).tEven κR j x := by
    intro x hx
    obtain ⟨hdom, hmem⟩ := hsite j hj x hx
    have hv := selected_even_value w u1 u2 (f u1).tOdd (f u2).tEven κ g hsel j hj
      (mulI x + (altCf w false).1) hmem
    have hi := selected_index_chart w j hj
    have hv' : g (mulI x + (altCf w false).1) =
        placedField w (f u1).tOdd (f u2).tEven κ (weakAltTurnIndex w j)
          (mulI x + (altCf w false).1) := by
      simpa [keptField, hi] using hv
    exact hκR j (by rcases hj with rfl | rfl | rfl | rfl <;> decide) x hdom hv'
  refine ⟨κR, ?_⟩
  by_cases hph : phase w = 1
  · simp only [WeakAltOddSelectedRespects.SelectedOddValues, Standard.phase_swapW, hph, if_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [oddSelectedBlock, hph] using hall 1 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 2 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 4 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 5 (by simp)
  · simp only [WeakAltOddSelectedRespects.SelectedOddValues, Standard.phase_swapW, hph, if_false]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [oddSelectedBlock, hph] using hall 1 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 2 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 4 (by simp)
    · simpa [oddSelectedBlock, hph] using hall 5 (by simp)

/-- The pullback respects the odd half-string at the actual swapped-word anchor. -/
theorem paper_rotated_respectsHalfV_of_transport (f : Word → JSlice) (w u1 u2 : Word)
    (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hn : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2))
    (hsel : WeakAltSelectedRespects.SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g)
    (hsite : SelectedSiteTransport f w u1 u2) :
    RespectsHalfV (altRevVAnchor paperJointData.anc (swapW w)) (vWordOf (swapW w) false)
      (rotatedField w g) := by
  obtain ⟨κR, hodd⟩ := selectedOddValues_of_transport f w u1 u2 g κ hg hn hr hsel hsite
  have hgr : GoodBelow paperJointData f (swapW w).length := by
    simpa [JointRot.length_swapW] using hg
  have hrr : regsAt (swapW w) = (some (swapW u2), some (swapW u1)) := by
    rw [JointRot.regsAt_swapW, hr]
    rfl
  exact WeakAltOddSelectedRespects.paper_odd_selected_respectsHalfV f (swapW w)
    (swapW u2) (swapW u1) (rotatedField w g) κR hgr hrr hodd

end FLatticePaper.Tiles.WeakAltOddRotationRespects

namespace FLatticePaper.Tiles.WeakAltOddRotationRespects

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt
open WeakAltCoherentHalfTurn WeakAltReflectedUse AltCorrectedNodeEven
open SurgicalWeak (regsAt)
open SurgicalAlt (RespectsHalfV altRevVAnchor)
open Standard (swapW IsBase)
open StandardClause (fracOdd fracEven)
open SiteStrings (hWordOf vWordOf)

/-- The four selected vertical blocks rotate into their selected horizontal blocks. -/
theorem selectedSiteTransport_paper (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length)
    (hr : regsAt w = (some u1, some u2)) : SelectedSiteTransport f w u1 u2 := by
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hs1 : (swapW u1).length < w.length := by simpa [JointRot.length_swapW] using hl1
  have hs2 : (swapW u2).length < w.length := by simpa [JointRot.length_swapW] using hl2
  have hRP := (WeakStepAssembly.slice_respects paperJointData f (swapW u2) (hg _ hs2).1).1
  have hRQ := (WeakStepAssembly.slice_respects paperJointData f (swapW u1) (hg _ hs1).1).2
  obtain ⟨⟨βP, hzP⟩, -⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg (swapW u2) hs2
  obtain ⟨-, ⟨βQ, hzQ⟩⟩ := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg (swapW u1) hs1
  have hNP := GlueRespectsAll.normal_of _ βP hzP
  have hNQ := GlueRespectsAll.normal_of _ βQ hzQ
  have regP := GlueRegister.regData_odd (swapW u2) _ _ hRP βP hNP
  have regQ := GlueRegister.regData_even (swapW u1) _ _ hRQ βQ hNQ
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hr])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hr])
  have qrev (j : ℕ) (hj : j < 6) (hj4 : j < 4) (hi : weakAltTurnIndex w j = 0)
      (x : Site) (hx : x ∈ WeakAltOddSelectedRespects.pReverse (swapW w) (swapW u2) j) :
      x - WeakAltOddSelectedRespects.oddOffset (swapW w) j ∈ (f (swapW u2)).tOdd.dom ∧
      mulI x + (altCf w false).1 ∈ WeakAltSelectedRespects.qForward w u2 := by
    have ho : keptOffset w 0 = mulI (WeakAltOddSelectedRespects.oddOffset (swapW w) j) +
        (altCf w false).1 - (texV1Even (fracEven u2) - (0, 1)) := by
      have hc := (weak_alt_turn_placements w j hj).2.1
      simpa [weakAltCopyOffset, WeakAltOddSelectedRespects.oddOffset, keptOffset, placedOffset,
        evenCopyIdx, hi, hj4, vQ1, hq] using hc
    constructor
    · exact AltGlueRespectsPaper.in_vRev hRP _ x hx
    · exact even_reverse_sites u2 _ _ _ x ho hx
  have qfwd (j : ℕ) (hj : j < 6) (hj4 : j < 4) (hi : weakAltTurnIndex w j = 3)
      (x : Site) (hx : x ∈ WeakAltOddSelectedRespects.pForward (swapW w) (swapW u2) j) :
      x - WeakAltOddSelectedRespects.oddOffset (swapW w) j ∈ (f (swapW u2)).tOdd.dom ∧
      mulI x + (altCf w false).1 ∈ WeakAltSelectedRespects.qReverse w u2 := by
    have ho : keptOffset w 2 = mulI (WeakAltOddSelectedRespects.oddOffset (swapW w) j) +
        (altCf w false).1 - (texV1Even (fracEven u2) - (0, 1)) := by
      have hc := (weak_alt_turn_placements w j hj).2.1
      simpa [weakAltCopyOffset, WeakAltOddSelectedRespects.oddOffset, keptOffset, placedOffset,
        evenCopyIdx, hi, hj4, vQ1, hq] using hc
    constructor
    · exact AltGlueRespectsPaper.in_v hRP regP _ x hx
    · exact even_forward_sites u2 _ _ _ x ho hx
  have prev (j : ℕ) (hj : j < 6) (hj4 : ¬ j < 4) (hi : weakAltTurnIndex w j = 4)
      (x : Site) (hx : x ∈ WeakAltOddSelectedRespects.qReverse (swapW w) (swapW u1) j) :
      x - WeakAltOddSelectedRespects.oddOffset (swapW w) j ∈ (f (swapW u1)).tEven.dom ∧
      mulI x + (altCf w false).1 ∈ WeakAltSelectedRespects.pForward w u1 := by
    have ho : keptOffset w 4 = mulI (WeakAltOddSelectedRespects.oddOffset (swapW w) j) +
        (altCf w false).1 - (texV1Odd (fracOdd u1) - (0, 1)) := by
      have hc := (weak_alt_turn_placements w j hj).2.1
      simpa [weakAltCopyOffset, WeakAltOddSelectedRespects.oddOffset, keptOffset, placedOffset,
        evenCopyIdx, hi, hj4, vP1, hp] using hc
    constructor
    · exact AltGlueRespectsPaper.in_vRev hRQ _ x hx
    · exact odd_reverse_sites u1 _ _ _ x ho hx
  have pfwd (j : ℕ) (hj : j < 6) (hj4 : ¬ j < 4) (hi : weakAltTurnIndex w j = 5)
      (x : Site) (hx : x ∈ WeakAltOddSelectedRespects.qForward (swapW w) (swapW u1) j) :
      x - WeakAltOddSelectedRespects.oddOffset (swapW w) j ∈ (f (swapW u1)).tEven.dom ∧
      mulI x + (altCf w false).1 ∈ WeakAltSelectedRespects.pReverse w u1 := by
    have ho : keptOffset w 5 = mulI (WeakAltOddSelectedRespects.oddOffset (swapW w) j) +
        (altCf w false).1 - (texV1Odd (fracOdd u1) - (0, 1)) := by
      have hc := (weak_alt_turn_placements w j hj).2.1
      simpa [weakAltCopyOffset, WeakAltOddSelectedRespects.oddOffset, keptOffset, placedOffset,
        evenCopyIdx, hi, hj4, vP1, hp] using hc
    constructor
    · exact AltGlueRespectsPaper.in_v hRQ regQ _ x hx
    · exact odd_forward_sites u1 _ _ _ x ho hx
  intro j hj x hx
  by_cases hph : phase w = 1
  · rcases hj with rfl | rfl | rfl | rfl
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        qrev 1 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        qfwd 2 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        pfwd 4 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        prev 5 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
  · rcases hj with rfl | rfl | rfl | rfl
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        qfwd 1 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        qrev 2 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        prev 4 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)
    · simpa [evenSelectedBlock, selectedKeptIndex, hph] using
        pfwd 5 (by decide) (by decide) (by simp [weakAltTurnIndex, W1Odd, hph]) x (by simpa [oddSelectedBlock, hph] using hx)

/-- The raw pullback of the selected even values respects the swapped odd half-string. -/
theorem paper_rotated_respectsHalfV (f : Word → JSlice) (w u1 u2 : Word)
    (g : Site → ℤ) (κ : ℕ → ℤ)
    (hg : GoodBelow paperJointData f w.length) (hn : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2))
    (hsel : WeakAltSelectedRespects.SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g) :
    RespectsHalfV (altRevVAnchor paperJointData.anc (swapW w)) (vWordOf (swapW w) false)
      (rotatedField w g) :=
  paper_rotated_respectsHalfV_of_transport f w u1 u2 g κ hg hn hr hsel
    (selectedSiteTransport_paper f w u1 u2 hg hr)

end FLatticePaper.Tiles.WeakAltOddRotationRespects
