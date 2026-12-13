import FLatticePaper.Tiles.LOppAltZeroTwoSecondSupport

/-! # The adjacent plain even donor

The signed odd period reaches an uncorrected even-register entry in either
phase. Its coordinate and first-period value law use the actual register.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoAdjacentPlain

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedHeadHeights
open LOppAltZeroTwoSecondSupport

/-- The signed first-period point in the standard odd tile. -/
def signedPoint (v : Word) (t : Site) : Site :=
  let A := vP1 (v ++ [Digit.two])
  if W1Odd v then t - A else t + A

/-- The offset of the plain negative even entry adjacent to that point. -/
def plainOffset (v : Word) : Site :=
  p0Off v .q1DMinus + if W1Odd v then 0 else vQ1 v

/-- The actual plain negative even-register piece is entry four in the odd
phase and entry five in the even phase, including after a final three. -/
theorem plain_entry (D : JointData) (f : Word → JSlice) (v q : Word)
    (hq : (regsAt v).2 = some q) :
    (TileStepAssembly.tOP D f v)[if W1Odd v then 4 else 5]? =
      some (stdPiece (f q).tEven (plainOffset v) (aP2 v)) := by
  have hql : q.length < v.length := JointInduction.regsAt_lt v q (Or.inr hq)
  have hb : below f v q = f q := JointRot.below_of_lt f v q hql
  cases ho : W1Odd v <;>
    simp [TileStepAssembly.tOP, tileOddPieces, plainOffset, hq, regOdo, hb,
      ho, p0Aff, pairAffine, aP2, offsetA]

set_option maxHeartbeats 400000 in
/-- The translated fourth-entry coordinate is the plain donor coordinate
plus the signed first period of the selected even register. -/
theorem translated_coordinate (v : Word) (C z : Site) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let U := vQ1 v
    let t := z - (C + q0Off u .p1DMinus)
    let r := signedPoint v t - plainOffset v
    (z - B) - (C + q0Off u .q1Plus) =
      if W1Odd v then r + U else r - U := by
  dsimp only
  let u := v ++ [Digit.two]
  let B := vP2 u
  let U := vQ1 v
  let t := z - (C + q0Off u .p1DMinus)
  let T := oddLInitOff v true + vP2 v
  have h₀ := (translated_fourth_offset v).1
  change B + q0Off u .q1Plus - q0Off u .p1DMinus = T at h₀
  have h₁ := translated_fourth_adjacent_offset v
  change (if W1Odd v then vP1 u + p0Off v .q1DMinus
      else p0Off v .q1DMinus + U - vP1 u) =
    T + (if W1Odd v then U else -U) at h₁
  have he : (z - B) - (C + q0Off u .q1Plus) = t - T := by
    rw [← h₀]
    dsimp [t]
    abel
  rw [he]
  cases ho : W1Odd v
  · simp only [ho, Bool.false_eq_true, if_false] at h₁ ⊢
    have hT : T = (p0Off v .q1DMinus + U - vP1 u) + U := by
      calc
        T = (T - U) + U := by abel
        _ = (p0Off v .q1DMinus + U - vP1 u) + U := by rw [h₁]; abel
    change t - T = signedPoint v t - plainOffset v - U
    unfold signedPoint plainOffset
    simp only [ho, Bool.false_eq_true, if_false]
    change t - T = t + vP1 u - (p0Off v .q1DMinus + U) - U
    rw [hT]
    abel
  · simp only [ho, if_true] at h₁ ⊢
    have hT : T = (vP1 u + p0Off v .q1DMinus) - U := by
      calc
        T = (T + U) - U := by abel
        _ = (vP1 u + p0Off v .q1DMinus) - U := by rw [h₁]
    change t - T = signedPoint v t - plainOffset v + U
    unfold signedPoint plainOffset
    simp only [ho, if_true, add_zero]
    change t - T = t - vP1 u - p0Off v .q1DMinus + U
    rw [hT]
    abel

/-- A zero-slope first-tile normalization makes the first period value
unchanged wherever both points are in the standard tile. -/
theorem first_period_value (o : PartialOdometer) (A B α : Site)
    (hzero : JointRot.SlopeZero o) (hT : TileTranslation o A B α) :
    ∀ x ∈ o.dom, x + A ∈ o.dom → o.val (x + A) = o.val x := by
  obtain ⟨β₀, hN₀⟩ := hzero
  obtain ⟨γ, β, hN, hfirst, _⟩ := hT
  have hγ : γ = 0 := (JointRot.firstTileNormal_unique o γ 0 β β₀ hN hN₀).1
  subst γ
  intro x hx hxA
  have h := hfirst x hx hxA
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h
  linarith

/-- The signed first-period point of the actual odd tile has the same value
as the original point whenever both lie in the tile. -/
theorem signed_odd_value (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    ∀ t ∈ (f v).tOdd.dom, signedPoint v t ∈ (f v).tOdd.dom →
      (f v).tOdd.val (signedPoint v t) = (f v).tOdd.val t := by
  let u := v ++ [Digit.two]
  have hv : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hT : TileTranslation (f v).tOdd (vP1 u) (vP2 u) (aP2 u) := by
    simpa only [vP1, vP2, aP2, ← (JointRot.parents_of_regs u).1 v hr] using (hg v hv).2.2.1.1
  have hzero : JointRot.SlopeZero (f v).tOdd :=
    (JointRot.family_slopes D f v.length (fun w hw => (hg w (lt_of_le_of_lt hw hv)).1)
      (JointRot.baseSlopes_paper D hS hA) v le_rfl).1
  have h := first_period_value _ _ _ _ hzero hT
  intro t ht ht'
  cases ho : W1Odd v
  · have hs : t + vP1 u ∈ (f v).tOdd.dom := by simpa [signedPoint, u, ho] using ht'
    simpa [signedPoint, u, ho] using h t ht hs
  · have hs : t - vP1 u ∈ (f v).tOdd.dom := by simpa [signedPoint, u, ho] using ht'
    have he : t - vP1 u + vP1 u = t := by abel
    have hv' := h (t - vP1 u) hs (by rw [he]; exact ht)
    rw [he] at hv'
    simpa [signedPoint, u, ho] using hv'.symm

/-- On the selected even register the signed first period has zero value
increment wherever both points are in the register tile. -/
theorem signed_even_value (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (v q : Word)
    (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    ∀ r ∈ (f q).tEven.dom,
      (if W1Odd v then r + vQ1 v else r - vQ1 v) ∈ (f q).tEven.dom →
      (f q).tEven.val (if W1Odd v then r + vQ1 v else r - vQ1 v) = (f q).tEven.val r := by
  have hv : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hqv := JointInduction.regsAt_lt v q (Or.inr hq)
  have hql : q.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := lt_trans hqv hv
  have hT : TileTranslation (f q).tEven (vQ1 v) (vQ2 v) (aQ2 v) := by
    simpa only [vQ1, vQ2, aQ2, ← (JointRot.parents_of_regs v).2 q hq] using
      (hg q hql).2.2.1.2.1
  have hzero : JointRot.SlopeZero (f q).tEven :=
    (JointRot.family_slopes D f q.length (fun w hw => (hg w (lt_of_le_of_lt hw hql)).1)
      (JointRot.baseSlopes_paper D hS hA) q le_rfl).2.1
  have h := first_period_value _ _ _ _ hzero hT
  intro r hr hr'
  cases ho : W1Odd v
  · have hs : r - vQ1 v ∈ (f q).tEven.dom := by simpa [ho] using hr'
    have he : r - vQ1 v + vQ1 v = r := by abel
    have hv' := h (r - vQ1 v) hs (by rw [he]; exact hr)
    rw [he] at hv'
    simpa [ho] using hv'.symm
  · have hs : r + vQ1 v ∈ (f q).tEven.dom := by simpa [ho] using hr'
    simpa [ho] using h r hr hs

/-- The odd child reads the plain adjacent even entry with its actual
affine factor and a single normalization constant. -/
theorem plain_entry_reading (D : JointData) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    ∃ k : ℤ, ∀ t, signedPoint v t - plainOffset v ∈ (f q).tEven.dom →
      (f v).tOdd.val (signedPoint v t) =
        (f q).tEven.val (signedPoint v t - plainOffset v) +
          dotS (aP2 v) (signedPoint v t) + k := by
  let E := stdPiece (f q).tEven (plainOffset v) (aP2 v)
  have hvlen : v.length < ((v ++ [Digit.two]) ++ [Digit.three]).length := by simp
  have hR := (((hg v hvlen).1.2.2.1.2.1 hv).1 :
    RespectsPieces (f v).tOdd (TileStepAssembly.tOP D f v))
  have hE : E ∈ TileStepAssembly.tOP D f v := List.mem_of_getElem? (plain_entry D f v q hq)
  obtain ⟨k, hk⟩ := hR.2 E hE
  refine ⟨k, ?_⟩
  intro t ht
  have hz : signedPoint v t ∈ E.placed := JointRot.mem_placed.mpr ht
  have h := hk (signedPoint v t) hz (by simp [E, stdPiece])
  exact h

/-- The fourth entry at the translated point is precisely the signed
first-period neighbor of the plain adjacent even donor coordinate. -/
theorem translated_fourth_iff (f : Word → JSlice) (v q : Word) (z : Site) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let B := vP2 u
    let t := z - (C + q0Off u .p1DMinus)
    let r := signedPoint v t - plainOffset v
    (z - B) - C ∈ (stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)).placed ↔
      (if W1Odd v then r + vQ1 v else r - vQ1 v) ∈ (f q).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let B := vP2 u
  rw [JointRot.mem_placed]
  change (z - B) - C - q0Off u .q1Plus ∈ (f q).tEven.dom ↔ _
  have he : (z - B) - C - q0Off u .q1Plus =
      (z - B) - (C + q0Off u .q1Plus) := by abel
  rw [he, translated_coordinate v C z]

/-- On the actual entry-two overlap, an adjacent-register membership gives
the corrected odd value in terms of the plain even donor. The fourth entry
at the translated point is the signed-period neighbor of that donor. -/
theorem second_entry_plain_reduction (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hB : PaperAltBdry D)
    (hlS : D.lSides = paperLSides) (f : Word → JSlice) (v q : Word)
    (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (hg : GoodBelow D f ((v ++ [Digit.two]) ++ [Digit.three]).length) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∃ c k : ℤ, ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      let t := z - (C + q0Off u .p1DMinus)
      let r := signedPoint v t - plainOffset v
      (r ∈ (f q).tEven.dom →
        ((f v).lOdd true false).val t =
          (f q).tEven.val r + dotS (aP2 v) (signedPoint v t) + k + c) ∧
      (r ∈ (f q).tEven.dom →
        (if W1Odd v then r + vQ1 v else r - vQ1 v) ∈ (f q).tEven.dom →
        (f q).tEven.val (if W1Odd v then r + vQ1 v else r - vQ1 v) =
          (f q).tEven.val r) ∧
      ((z - vP2 u) - C ∈
        (stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)).placed ↔
        (if W1Odd v then r + vQ1 v else r - vQ1 v) ∈ (f q).tEven.dom) := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let n := ((v ++ [Digit.two]) ++ [Digit.three]).length
  have hlen : u.length < n := by simp [u, n]
  have hvlen : v.length < n := lt_trans (by simp [u]) hlen
  have hdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  obtain ⟨c, _, _, _, hc⟩ :=
    second_entry_retained_values D hS hB hlS f v hv n hg hlen
  obtain ⟨k, hk⟩ := plain_entry_reading D f v q hv hq hg
  refine ⟨c, k, ?_⟩
  intro z hz hp
  let t := z - (C + q0Off u .p1DMinus)
  let r := signedPoint v t - plainOffset v
  have hs := second_entry_retained_support D hS hB f v hv n hg hlen z hz hp
  have ht : t ∈ (f v).tOdd.dom := by rw [hdom]; exact hs.1
  have ht' : signedPoint v t ∈ (f v).tOdd.dom := by
    rw [hdom]
    simpa only [signedPoint, (ConnectedAltL.fracOdd_snoc_two v).1] using hs.2.1
  have he := signed_odd_value D hS hA f v hg t ht ht'
  have hc' := (hc z hz hp).2.2
  refine ⟨?_, ?_, translated_fourth_iff f v q z⟩
  · intro hr
    have hv' := hk t hr
    rw [← he] at hc'
    rw [hv'] at hc'
    exact hc'
  · exact signed_even_value D hS hA f v q hq hg r

end FLatticePaper.Tiles.LOppAltZeroTwoAdjacentPlain
