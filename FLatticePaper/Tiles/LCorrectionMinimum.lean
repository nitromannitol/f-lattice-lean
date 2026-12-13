import FLatticePaper.Tiles.EvenBasePrefixException
import FLatticePaper.Tiles.LPiecesAgreeAssembly
import FLatticePaper.Tiles.LStepBasePrefix
import FLatticePaper.Tiles.OddBasePrefixException
import FLatticePaper.Tiles.JointFamilyPaper

/-!
# Pointwise minima of the L-corrected pieces

Outside the exception mask each placed piece already gives the value of the
glued odometer. At an exceptional site the first head is one unit above the
last stem, which is an untrimmed piece at that site.
-/

namespace FLatticePaper.Tiles.LCorrectionMinimum

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointGlue JointInduction SurgicalWeak Standard
open LStepAssembly

private theorem exceptional_head_index (previous : List Piece) (head : ℕ → Piece) (n i : ℕ)
    {p : Piece} {x : Site} {H : Prop} (hp : (previous ++ (List.range n).map head)[i]? = some p) (hx : x ∈ p.exc)
    (hpref : ∀ q ∈ previous, q.exc = ∅) (hhead : ∀ j, x ∈ (head j).exc → j = 0 ∧ H) :
    i = previous.length ∧ H := by
  by_cases hi : i < previous.length
  · rw [List.getElem?_append_left hi] at hp
    rw [hpref p (List.mem_iff_getElem?.2 ⟨i, hp⟩)] at hx
    exact (Set.notMem_empty x hx).elim
  · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hp
    by_cases hj : i - previous.length < n
    · rw [List.getElem?_range hj, Option.map_some, Option.some.injEq] at hp
      subst p
      obtain ⟨hz, h⟩ := hhead (i - previous.length) hx
      exact ⟨by omega, h⟩
    · have hnone : (List.range n)[i - previous.length]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
      rw [hnone] at hp
      cases hp

/-- An exception of an odd correction lies in the first head of a nonempty pure-three prefix. -/
theorem odd_exception_index (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hd : OddLDefined w) (i : ℕ) (head : Piece) (x : Site)
    (hi : (LStepAssembly.oddPs D f w plus elong)[i]? = some head) (hx : x ∈ head.exc) :
    ∃ m k, w = List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two ∧ i = k + 2 := by
  let pre := stripTrailing Digit.two w
  let k := trailingCount Digit.two w
  let triple := !pre.isEmpty && pre.all (fun d => decide (d = Digit.three))
  simp only [LStepAssembly.oddPs, oddLPieces] at hi
  obtain ⟨hindex, htriple⟩ := exceptional_head_index (H := triple = true) _ _ _ i hi hx (by
    intro q hq
    rcases List.mem_append.1 hq with hs | hb
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
      rfl
    · rw [List.mem_singleton] at hb
      subst q
      rfl) (by
    intro j hj
    dsimp only at hj
    split_ifs at hj with h
    · have h' : (triple && j == 0) = true := h
      simpa only [Bool.and_eq_true, beq_iff_eq, and_comm] using h'
    · exact (Set.notMem_empty x hj).elim)
  have h3 : ∀ d ∈ pre, d = Digit.three := by
    have hparts : (!pre.isEmpty) = true ∧ pre.all (fun d => decide (d = Digit.three)) = true := by
      simpa only [triple, Bool.and_eq_true] using htriple
    simpa only [List.all_eq_true, decide_eq_true_eq] using hparts.2
  obtain ⟨m, l, hw⟩ := LPiecesAgreeAssembly.odd_base_prefix w hd (Or.inr (Or.inl h3))
  have hl : k = l := by
    dsimp [k]
    rw [hw]
    exact (LSidesOddV.wk2_trailing _ (TripleBaseProof.tb_trail (m + 1)) l).1
  have hlen : i = k + 2 := by simpa [k] using hindex
  exact ⟨m, l, hw, by rw [← hl]; exact hlen⟩

/-- An exception of an even correction lies in the first head of a nonempty pure-two prefix. -/
theorem even_exception_index (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hd : EvenLDefined w) (i : ℕ) (head : Piece) (x : Site)
    (hi : (LStepAssembly.evenPs D f w plus elong)[i]? = some head) (hx : x ∈ head.exc) :
    ∃ m k, w = List.replicate (m + 1) Digit.two ++ List.replicate k Digit.three ∧ i = k + (if plus then 3 else 2) := by
  let pre := stripTrailing Digit.three w
  let k := trailingCount Digit.three w
  let double := !pre.isEmpty && pre.all (fun d => decide (d = Digit.two))
  simp only [LStepAssembly.evenPs, evenLPieces] at hi
  obtain ⟨hindex, hdouble⟩ := exceptional_head_index (H := double = true) _ _ _ i hi hx (by
    intro q hq
    rcases List.mem_append.1 hq with hs | he
    · rcases List.mem_append.1 hs with hs | hb
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
        rfl
      · split_ifs at hb
        · simp at hb
        · rw [List.mem_singleton] at hb
          subst q
          rfl
    · split_ifs at he
      · rw [List.mem_singleton] at he
        subst q
        rfl
      · simp at he) (by
    intro j hj
    dsimp only at hj
    split_ifs at hj with h
    · have h' : (double && j == 0) = true := h
      simpa only [Bool.and_eq_true, beq_iff_eq, and_comm] using h'
    · exact (Set.notMem_empty x hj).elim)
  have h2 : ∀ d ∈ pre, d = Digit.two := by
    have hparts : (!pre.isEmpty) = true ∧ pre.all (fun d => decide (d = Digit.two)) = true := by
      simpa only [double, Bool.and_eq_true] using hdouble
    simpa only [List.all_eq_true, decide_eq_true_eq] using hparts.2
  obtain ⟨m, l, hw⟩ := LPiecesAgreeAssembly.even_base_prefix w hd (Or.inr (Or.inr h2))
  have hl : k = l := by
    dsimp [k]
    rw [hw]
    exact (LSidesEvenK.wk_trailing _ (LStepDouble.trail0 m) l).1
  have hphase : W1Odd w = false := by
    rw [hw]
    exact LStepDouble.w1_wk m l
  have hD : (!(stripTrailing Digit.three w).isEmpty &&
      (stripTrailing Digit.three w).all (fun d => decide (d = Digit.two))) = true := hdouble
  have hidx : i = k + (if plus then 3 else 2) := by
    cases plus <;> simpa [hD, hphase, k] using hindex
  exact ⟨m, l, hw, by rw [← hl]; exact hidx⟩

/-- The odometer is defined on the union of its placed pieces and gives their pointwise minimum there. -/
def IsMinOfPieces (o : PartialOdometer) (ps : List Piece) : Prop :=
  o.dom = pieceUnion ps ∧ ∃ κ : ℕ → ℤ, PiecesAgree ps κ ∧ ∀ x ∈ o.dom,
    IsLeast {z : ℤ | ∃ i p, ps[i]? = some p ∧ x ∈ p.placed ∧ z = pieceVal p x + κ i} (o.val x)

/-- A decomposition respected by an odometer gives the minimum when each exceptional value is at least an untrimmed value. -/
theorem isMinOfPieces_of_respectsPieces {o : PartialOdometer} {ps : List Piece}
    (h : RespectsPieces o ps) (hcov : PiecesCovered ps)
    (hexception : ∀ κ : ℕ → ℤ, PiecesAgree ps κ → ∀ i p, ps[i]? = some p → ∀ x ∈ p.placed, x ∈ p.exc →
      ∃ j q, ps[j]? = some q ∧ x ∈ q.placed ∧ x ∉ q.exc ∧ pieceVal q x + κ j ≤ pieceVal p x + κ i) :
    IsMinOfPieces o ps := by
  choose b hb using h.2
  let κ : ℕ → ℤ := fun i => if hi : i < ps.length then b ps[i] (List.getElem_mem hi) else 0
  have hval (i : ℕ) (p : Piece) (hi : ps[i]? = some p) (x : Site) (hx : x ∈ p.placed) (he : x ∉ p.exc) :
      o.val x = pieceVal p x + κ i := by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    simpa only [κ, dif_pos hlt, pieceVal] using hb ps[i] (List.getElem_mem hlt) x hx he
  have hag : PiecesAgree ps κ := by
    intro i j p q hp hq x hx hy hxe hye
    exact (hval i p hp x hx hxe).symm.trans (hval j q hq x hy hye)
  refine ⟨h.1, κ, hag, fun x hx => ?_⟩
  obtain ⟨i, p, hp, hxp, hxpe⟩ := hcov x (by rwa [← h.1])
  refine ⟨⟨i, p, hp, hxp, hval i p hp x hxp hxpe⟩, ?_⟩
  rintro z ⟨j, q, hq, hxq, rfl⟩
  by_cases hqexc : x ∈ q.exc
  · obtain ⟨k, r, hr, hxr, hrex, hle⟩ := hexception κ hag j q hq x hxq hqexc
    rw [hval k r hr x hxr hrex]
    exact hle
  · exact (hval j q hq x hxq hqexc).le

private theorem odd_last_stem (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool) :
    ∃ stem : Piece, (oddPs D f w plus elong)[trailingCount Digit.two w]? = some stem ∧ stem.exc = ∅ := by
  let ps := oddPs D f w plus elong
  let k := trailingCount Digit.two w
  have hk : k < ps.length := by
    dsimp only [ps, oddPs]
    rw [ConnectedL.oL_length]
    omega
  refine ⟨ps[k], List.getElem?_eq_getElem hk, ?_⟩
  exact (ConnectedL.oL_stem _ _ _ _ _ w plus elong k le_rfl hk).2.2

private theorem even_last_stem (D : JointData) (f : Word → JSlice) (w : Word) (plus elong : Bool) :
    ∃ stem : Piece, (evenPs D f w plus elong)[trailingCount Digit.three w]? = some stem ∧ stem.exc = ∅ := by
  let ps := evenPs D f w plus elong
  let k := trailingCount Digit.three w
  have hk : k < ps.length := by
    dsimp only [ps, evenPs]
    rw [ConnectedL.eL_length]
    omega
  refine ⟨ps[k], List.getElem?_eq_getElem hk, ?_⟩
  exact (ConnectedL.eL_stem _ _ _ _ _ w plus elong k le_rfl hk).2.2

/-- The odd L-corrected odometer is the pointwise minimum of its placed pieces, including the exceptional head. -/
theorem odd_lcorrection_minimum (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hg : GoodBelow D f w.length) (hd : OddLDefined w) (o : PartialOdometer)
    (h : RespectsPieces o (oddPs D f w plus elong)) : IsMinOfPieces o (oddPs D f w plus elong) := by
  apply isMinOfPieces_of_respectsPieces h (oddLPieces_covered _ _ _ _ _ w plus elong)
  intro κ hag i head hi x _ hx
  obtain ⟨m, k, rfl, rfl⟩ := odd_exception_index D f w plus elong hd i head x hi hx
  obtain ⟨stem, hs, he⟩ := odd_last_stem D f _ plus elong
  rw [(LSidesOddV.wk2_trailing _ (TripleBaseProof.tb_trail (m + 1)) k).1] at hs
  obtain ⟨hxs, -, hdiff⟩ := OddBasePrefixException.odd_first_head_exception_values D hS hA f m k plus elong
    hg κ hag stem head hs hi x hx
  exact ⟨k, stem, hs, hxs, by rw [he]; exact Set.notMem_empty x, by omega⟩

/-- The even L-corrected odometer is the pointwise minimum of its placed pieces, including the exceptional head. -/
theorem even_lcorrection_minimum (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w : Word) (plus elong : Bool)
    (hg : GoodBelow D f w.length) (hd : EvenLDefined w) (o : PartialOdometer)
    (h : RespectsPieces o (evenPs D f w plus elong)) : IsMinOfPieces o (evenPs D f w plus elong) := by
  apply isMinOfPieces_of_respectsPieces h (evenLPieces_covered _ _ _ _ _ w plus elong)
  intro κ hag i head hi x _ hx
  obtain ⟨n, k, rfl, rfl⟩ := even_exception_index D f w plus elong hd i head x hi hx
  obtain ⟨stem, hs, he⟩ := even_last_stem D f _ plus elong
  rw [(LSidesEvenK.wk_trailing _ (LStepDouble.trail0 n) k).1] at hs
  obtain ⟨hxs, -, hdiff⟩ := (EvenBasePrefixException.even_base_first_head_exception D hS hA f n k plus elong
    hg κ hag stem head hs hi).2 x hx
  exact ⟨k, stem, hs, hxs, by rw [he]; exact Set.notMem_empty x, by omega⟩

/-- The L-corrections in the joint family are pointwise minima, with constants on their actual recursive pieces. -/
theorem lcorrection_minimum_of_family (f : Word → JSlice) (hf : IsJointFamily JointFamilyPaper.paperJointData f)
    (w : Word) (plus elong : Bool) :
    (OddLDefined w → IsMinOfPieces ((f w).lOdd plus elong) (oddPs JointFamilyPaper.paperJointData f w plus elong)) ∧
    (EvenLDefined w → IsMinOfPieces ((f w).lEven plus elong) (evenPs JointFamilyPaper.paperJointData f w plus elong)) := by
  have hg : GoodBelow JointFamilyPaper.paperJointData f w.length := fun u _ => hf u
  have hL := (hf w).1.2.2.2
  exact ⟨fun hd => odd_lcorrection_minimum _ JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w plus elong
    hg hd _ (hL.1 plus elong hd).1,
    fun hd => even_lcorrection_minimum _ JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w plus elong
    hg hd _ (hL.2 plus elong hd).1⟩

end FLatticePaper.Tiles.LCorrectionMinimum
