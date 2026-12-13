import FLatticePaper.Tiles.GlueRequiredParts
import FLatticePaper.Tiles.WeakAltSelection
import FLatticePaper.Tiles.WeakAltSelectedV1
import FLatticePaper.Tiles.WeakAltSelectedV2
import FLatticePaper.Tiles.WeakAltExpandedCross
import FLatticePaper.Tiles.WeakAltExpandedContactAssembly
import FLatticePaper.Tiles.WeakAltFullPairs

/-! The corrected even weak alternate from the required marked values. -/

namespace FLatticePaper.Tiles.WeakAltSelectedGlue

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper
open Standard (IsBase oddTile evenTile stateAt)
open SurgicalWeak (regsAt)
open SurgicalAltTiles (altEvenTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (hWordOf vWordOf halfTurnCentre)
open StandardClause (fracEven)
open WeakAltExpandedMasks WeakAltExpandedCross WeakAltExpandedContactAssembly
open WeakAltFullPairs WeakAltPartialPairBridge
open WeakAltSelectedV1 WeakAltSelectedV2 WeakAltSelectedRespects
open WeakAltCoherentHalfTurn WeakAltReflectedUse WeakAltSelection
open ClosedPathAlt

/-- The two partial copies only impose their marked values. The four other copies impose all their values. -/
def OnRequired (w u : Word) (i : ℕ) (x : Site) : Prop :=
  if i = 0 then x ∈ firstPhysical w u
  else if i = 2 then x ∈ oppositePhysical w u
  else True

/-- The required portion of each finite placed parent domain. -/
noncomputable def requiredDomains (w u : Word) (P Q : PartialOdometer) (i : Fin 6) : Finset Site := by
  classical
  exact (fullDomains w P Q i).filter (OnRequired w u i)

theorem fullDomain_iff (w : Word) (P Q : PartialOdometer) (i : Fin 6) (x : Site) :
    x ∈ fullDomains w P Q i ↔ InPlaced w P Q i x := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    simpa [InPlaced] using hz
  · intro h
    exact Finset.mem_image.2 ⟨x - keptOffset w i, h, sub_add_cancel _ _⟩

theorem requiredDomain_iff (w u : Word) (P Q : PartialOdometer) (i : Fin 6) (x : Site) :
    x ∈ requiredDomains w u P Q i ↔ InPlaced w P Q i x ∧ OnRequired w u i x := by
  classical
  rw [requiredDomains, Finset.mem_filter, fullDomain_iff]

/-- The constant vector is indexed in the original six-copy order throughout. -/
def RequiredValues (w u : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Field) : Prop :=
  ∀ i < 6, ∀ x, InPlaced w P Q i x → OnRequired w u i x → g x = keptField w P Q κ i x

/-- The two full Q copies are separated by the first period of the even child. -/
theorem fullQ_disjoint (w : Word) (hw : ¬ IsBase w) (P Q : PartialOdometer)
    (hQ : Q.dom = (stateAt w).tEven) (x : Site)
    (h1 : InPlaced w P Q 1 x) (h3 : InPlaced w P Q 3 x) : False := by
  let v := vP1 w + vQ1 w
  change x - keptOffset w 1 ∈ Q.dom at h1
  change x - keptOffset w 3 ∈ Q.dom at h3
  rw [hQ] at h1 h3
  by_cases hph : phase w = 1
  · have ho := (altEven_of w hph).1
    have hs := (altEven_of w hph).2.2.2
    have hoff : keptOffset w 3 - keptOffset w 1 = v := by
      simp [keptOffset, placedOffset, AltCorrectedNodeEven.evenCopyIdx, ho, hs, v, vP1, vQ1]
      all_goals abel
    have he : (x - keptOffset w 3) + v = x - keptOffset w 1 := by rw [← hoff]; abel
    exact even_register_period_disjoint w hw _ h3 (by
      change x - keptOffset w 3 + v ∈ (stateAt w).tEven
      rw [he]; exact h1)
  · have ho := (altEven_ef w hph).1
    have hs := (altEven_ef w hph).2.2.2
    have hoff : keptOffset w 1 - keptOffset w 3 = v := by
      simp [keptOffset, placedOffset, AltCorrectedNodeEven.evenCopyIdx, ho, hs, v, vP1, vQ1]
    have he : (x - keptOffset w 1) + v = x - keptOffset w 3 := by rw [← hoff]; abel
    exact even_register_period_disjoint w hw _ h1 (by
      change x - keptOffset w 1 + v ∈ (stateAt w).tEven
      rw [he]; exact h3)

/-- The two full P copies have the phase-dependent separated offsets. -/
theorem fullP_disjoint (v : Word) (hw : ¬ IsBase (v ++ [Digit.three])) (P Q : PartialOdometer)
    (hP : P.dom = (stateAt (v ++ [Digit.three])).tOdd) (x : Site)
    (h4 : InPlaced (v ++ [Digit.three]) P Q 4 x)
    (h5 : InPlaced (v ++ [Digit.three]) P Q 5 x) : False := by
  let w := v ++ [Digit.three]
  let U := vQ1 w
  let B := vP2 w
  let V := vQ2 w
  change x - keptOffset w 4 ∈ P.dom at h4
  change x - keptOffset w 5 ∈ P.dom at h5
  rw [hP] at h4 h5
  have hsep := odd_register_copies_disjoint v hw (x - keptOffset w 5) h5
  by_cases hph : phase w = 1
  · have hr := (altEven_of w hph).2.1
    have hoff : keptOffset w 5 - keptOffset w 4 = B + V + U + U := by
      simp [keptOffset, placedOffset, AltCorrectedNodeEven.evenCopyIdx, hr, B, V, U, vP2, vQ1, vQ2]
      all_goals abel
    have he : (x - keptOffset w 5) + (B + V + U + U) = x - keptOffset w 4 := by
      rw [← hoff]
      abel
    exact hsep.1 (by
      change x - keptOffset w 5 + (B + V + U + U) ∈ (stateAt w).tOdd
      rw [he]; exact h4)
  · have hr := (altEven_ef w hph).2.1
    have hoff : keptOffset w 5 - keptOffset w 4 = B + V - U - U := by
      simp [keptOffset, placedOffset, AltCorrectedNodeEven.evenCopyIdx, hr, B, V, U, vP2, vQ1, vQ2]
      all_goals abel
    have he : (x - keptOffset w 5) + (B + V - U - U) = x - keptOffset w 4 := by
      rw [← hoff]
      abel
    exact hsep.2 (by
      change x - keptOffset w 5 + (B + V - U - U) ∈ (stateAt w).tOdd
      rw [he]; exact h4)

/-- The marked vertical endpoint conditions imply the corresponding required domain constraints. -/
theorem required_of_selected_vertical (w u : Word) (hu : (regsAt w).2 = some u)
    (i : ℕ) (x : Site) (hx : OnSelectedV w u i x) : OnRequired w u i x := by
  have hc : halfTurnCentre (evenTile u) = centre w := by
    rw [StdHalfTurnCentre.stdCentre_even]
    simp [centre, (WeakStepAssembly.regsAt_parents w).2 u hu]
  have hoff : keptOffset w 2 = copyOffset w 2 := rfl
  by_cases hi : i = 0
  · subst i
    change x ∈ firstPhysical w u
    exact firstMask_subset w u hu (Or.inr hx)
  · by_cases hj : i = 2
    · subst i
      have hx' : x ∈ oppositePhysical w u := by
        rw [oppositePhysical_iff]
        apply firstMask_subset w u hu
        right
        let z := x - keptOffset w 2
        by_cases hp : phase w = 1
        · have hm : z ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0) := by
            simpa [OnSelectedV, hp, WeakAltFirstVectorGeometry.evenRegisterVerticalMinus, z] using hx
          have h := (ReflectedCoverConverse.vFwd_halfTurn_even u (centre w - z)).2 (by
            rw [hc, show centre w - (centre w - z) = z by abel]
            exact hm)
          simp only [if_pos hp]
          change centre w - (x - copyOffset w 2) ∈ placedSites
            (vStringAt (vWordOf u true) (lastPosOf (hStringAt (hWordOf u true) (0, 0))))
          rw [← hoff]
          exact h
        · have hm : z ∈ placedSites (vStringAt (vWordOf u true)
              (lastPosOf (hStringAt (hWordOf u true) 0))) := by
            simpa [OnSelectedV, hp, WeakAltFirstVectorGeometry.evenRegisterVerticalPlus, z] using hx
          have h := (ReflectedCoverConverse.vFwd_halfTurn_even u z).1 hm
          simp only [if_neg hp]
          change centre w - (x - copyOffset w 2) ∈ placedSites
            (vRevStringAt (vWordOf u true).reverse (0, 0))
          rw [← hoff, ← hc]
          exact h
      simpa [OnRequired] using hx'
    · simp [OnRequired, hi, hj]

/-- Exact horizontal values on the two selected partial sides and the two full P copies. -/
theorem horizontal_values (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length) (hr : regsAt w = (some u1, some u2))
    (κ : ℕ → ℤ) (g : Field)
    (h : RequiredValues w u2 (f u1).tOdd (f u2).tEven κ g) :
    SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ g := by
  have hr₁ : (regsAt w).1 = some u1 := by rw [hr]
  have hr₂ : (regsAt w).2 = some u2 := by rw [hr]
  have hl₁ := regsAt_lt w u1 (Or.inl hr₁)
  have hl₂ := regsAt_lt w u2 (Or.inr hr₂)
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 hr₂
  have hRP := (WeakStepAssembly.slice_respects paperJointData f u1 (hg _ hl₁).1).1
  have hRQ := (WeakStepAssembly.slice_respects paperJointData f u2 (hg _ hl₂).1).2
  have hn := TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f w.length hg
  obtain ⟨⟨βP, hp⟩, -⟩ := hn u1 hl₁
  obtain ⟨-, ⟨βQ, hqN⟩⟩ := hn u2 hl₂
  have RP := GlueRegister.regData_odd u1 _ _ hRP βP (GlueRespectsAll.normal_of _ _ hp)
  have RQ := GlueRegister.regData_even u2 _ _ hRQ βQ (GlueRespectsAll.normal_of _ _ hqN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    apply h 0 (by decide)
    · exact AltGlueRespectsPaper.in_h hRQ (keptOffset w 0) x hx
    · exact firstMask_subset w u2 hr₂ (qForward_in_firstMask w u2 x hx)
  · intro x hx
    exact h 4 (by decide) x (AltGlueRespectsPaper.in_h hRP (keptOffset w 4) x hx) trivial
  · intro x hx
    apply h 2 (by decide)
    · exact AltGlueRespectsPaper.in_hRev hRQ RQ (keptOffset w 2) x hx
    · change x ∈ oppositePhysical w u2
      apply (oppositePhysical_iff w u2 x).2
      exact firstMask_subset w u2 hr₂ (qReverse_in_oppositeMask w u2 hq x hx)
  · intro x hx
    exact h 5 (by decide) x (AltGlueRespectsPaper.in_hRev hRP RP (keptOffset w 5) x hx) trivial

/-- A single assignment of constants and one field realize both lattice laws and the required marks. -/
theorem paper_even_selected_glue (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    let w := v ++ [Digit.three]
    ∃ (o : PartialOdometer) (κ : ℕ → ℤ),
      o.dom = altEvenTile paperAltBaseTiles w ∧
      RequiredValues w u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      SelectedValues w u1 u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      AltLatticeEven w o ∧
      SurgicalAlt.RespectsHalfH (SurgicalAlt.altFwdHAnchor paperJointData.anc w) (hWordOf w true) o.val := by
  classical
  let w := v ++ [Digit.three]
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  have hr₁ : (regsAt w).1 = some u1 := by rw [hr]
  have hr₂ : (regsAt w).2 = some u2 := by rw [hr]
  have hl₁ := regsAt_lt w u1 (Or.inl hr₁)
  have hl₂ := regsAt_lt w u2 (Or.inr hr₂)
  have hp₁ : P.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hg _ hl₁).1).1, paper_S]
    rfl
  have hq₂ : Q.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hg _ hl₂).1).2, paper_S]
    rfl
  have hp := (WeakStepPaper.regsAt_tiles w).1 u1 hr₁
  have hq := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 hr₂
  obtain ⟨κ, hA, h01, -, hc, ht⟩ := paper_lastThree_exact_kept_halfTurn f v u1 u2 hg hw hr
  let D := fullDomains w P Q
  let K : ℕ → Finset Site := fun i => if hi : i < 6 then requiredDomains w u2 P Q ⟨i, hi⟩ else ∅
  let Kf := requiredDomains w u2 P Q
  have hK (i : ℕ) (hi : i < 6) (x : Site) : x ∈ K i ↔ InPlaced w P Q i x ∧ OnRequired w u2 i x := by
    simpa [K, dif_pos hi] using requiredDomain_iff w u2 P Q ⟨i, hi⟩ x
  have hs (i : ℕ) (hi : i < 6) (x : Site) (hx : x ∈ K i) : x ∈ copies w u1 u2 i :=
    (mem_fullDomains w u1 u2 P Q hp₁ hq₂ ⟨i, hi⟩ x).1
      ((fullDomain_iff w P Q ⟨i, hi⟩ x).2 ((hK i hi x).1 hx).1)
  have hK01 (x : Site) (h0 : x ∈ K 0) (h1 : x ∈ K 1) :
      keptField w P Q κ 0 x = keptField w P Q κ 1 x := by
    have hm := ((hK 0 (by decide) x).1 h0).2
    have hd := ((hK 1 (by decide) x).1 h1).1
    exact forward_expanded f v u1 u2 hw hg hr κ hA h01 x hm hd
  have hK02 (x : Site) (h0 : x ∈ K 0) (h2 : x ∈ K 2) :
      keptField w P Q κ 0 x = keptField w P Q κ 2 x := by
    obtain ⟨hd₀, hm₀⟩ := (hK 0 (by decide) x).1 h0
    obtain ⟨hd₂, hm₂⟩ := (hK 2 (by decide) x).1 h2
    exact cross_contact_values f v u1 u2 hw hg hr κ ht x hm₀ hm₂ hd₀ hd₂
  have hK23 (x : Site) (h2 : x ∈ K 2) (h3 : x ∈ K 3) :
      keptField w P Q κ 2 x = keptField w P Q κ 3 x := by
    obtain ⟨hd₂, hm₂⟩ := (hK 2 (by decide) x).1 h2
    have hd₃ := ((hK 3 (by decide) x).1 h3).1
    exact reflected_expanded f v u1 u2 hw hg hr κ hA h01 ht x
      ((oppositePhysical_iff w u2 x).1 hm₂) hd₂ hd₃
  have hK13 : Disjoint (K 1) (K 3) := Finset.disjoint_left.2 fun x h1 h3 =>
    fullQ_disjoint w hw P Q (hq₂.trans hq.symm) x
      ((hK 1 (by decide) x).1 h1).1 ((hK 3 (by decide) x).1 h3).1
  have hK45 : Disjoint (K 4) (K 5) := Finset.disjoint_left.2 fun x h4 h5 =>
    fullP_disjoint v hw P Q (hp₁.trans hp.symm) x
      ((hK 4 (by decide) x).1 h4).1 ((hK 5 (by decide) x).1 h5).1
  have hcons := required_fields_agree w u1 u2 P Q κ hw hp hq hA K hs hK01 hK02 hK23 hK13 hK45
  have hcommon (i j : Fin 6) (x : Site) (hi : x ∈ Kf i) (hj : x ∈ Kf j) :
      keptField w P Q κ i x = keptField w P Q κ j x := by
    exact hcons i j x (by simpa [K, Kf, i.isLt] using hi) (by simpa [K, Kf, j.isLt] using hj)
  obtain ⟨E, g, hE, hcover, hval⟩ := glue_required_parts D Kf (fun i => keptField w P Q κ i)
    (fun i => Finset.filter_subset _ _) hcommon
  have hd : Finset.univ.biUnion E = altEvenTile paperAltBaseTiles w := by
    rw [hcover]
    exact fullDomains_union w u1 u2 P Q hp₁ hq₂ hw (by simp [w]) hp hq
  let o : PartialOdometer := ⟨Finset.univ.biUnion E, g⟩
  have hreq : RequiredValues w u2 P Q κ g := by
    intro i hi x hx hm
    let j : Fin 6 := ⟨i, hi⟩
    exact hval j x ((hE j).1 ((requiredDomain_iff w u2 P Q j x).2 ⟨hx, hm⟩))
  have hh := horizontal_values f w u1 u2 hg hr κ g hreq
  have h1 := weak_even_v1_of_selected f v u1 u2 hg hw hr o κ hd hA hc ht
    (fun i hi x hx hm => hreq i hi x hx (required_of_selected_vertical w u2 hr₂ i x hm))
  have h2 := weak_even_v2_of_selected f v u1 u2 hg hw hr o κ hd hh
  refine ⟨o, κ, hd, hreq, hh, ⟨h1, h2⟩, ?_⟩
  exact paper_selected_anchored_respects f w u1 u2 o.val κ hg hr hh

end FLatticePaper.Tiles.WeakAltSelectedGlue
