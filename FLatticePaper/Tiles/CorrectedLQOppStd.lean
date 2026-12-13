import FLatticePaper.Tiles.CorrectedLQOpp
import FLatticePaper.Tiles.CorrectedAdjacentPCompat

/-! # The short L entry of the odd standard decomposition against its opposite Q copy (after `1 3^k 3`, `k ≥ 1`)

The short even L-correction of `u = v 3` is, up to one translation and one affine change, the alternate odometer of `u`
(`lShort_ext`): its pieces are its first stem (the odd copy of `aEP` of `u`), the pieces of the elongated L-correction of `v`
of the same sign (`snoc_three_long`, from `CorrectedLAdjacentP.snoc_three`) and its last head (the first head of the other
sign, `CorrectedLQOpp.column_end`), and its overlap graph is connected. The overlap with the opposite copy of `T(q_1)` lies in
the sub-copy `oppSub` of `T(q_1)` (`OppSubStd`), the same translate of a Q entry of `aEP` of `u`, so the entries differ by a
constant there (`opp_std`). -/

namespace FLatticePaper.Tiles.CorrectedLQOppStd

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tOP tEP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells cellData domOdo)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedEvenRows (start)
open FLatticePaper.Tiles.CorrectedHeadHeights (outerAff)
open FLatticePaper.Tiles.CorrectedLAdjacentP (startAff moved)
open FLatticePaper.Tiles.CorrectedLQ (offQ affQ aEP_entries)
open FLatticePaper.Tiles.CorrectedLQOpp (head_moved column_end oppOff oppAff oppSub opp_off opp_aff)

/-! ### The short L-correction of `v 3` -/

section
variable (S : SurgicalWeak.WeakData) (pO pE aO aE : Word → PartialOdometer)

theorem eMid_length (v : Word) (plus : Bool) :
    (JointRot.eMid S pO pE (v ++ [Digit.three]) plus).length = (JointRot.eMid S pO pE v plus).length := by
  have st : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
    rw [JointRot.stripTrailing_snoc]; rfl
  have hw : W1Odd (v ++ [Digit.three]) = W1Odd v := ConnectedAltL.W1Odd_snoc_three v
  unfold JointRot.eMid
  simp only [st, hw, List.length_append]
  split_ifs <;> rfl

theorem evenLPieces_length (w : Word) (plus elong : Bool) :
    (evenLPieces S pO pE aO aE w plus elong).length =
      trailingCount Digit.three w + 1 + (JointRot.eMid S pO pE w plus).length +
        (2 * (trailingCount Digit.three w + 1) - (if elong then 0 else 1)) := by
  rw [JointRot.evenLPieces_split]
  simp only [List.length_append, List.length_map, List.length_range]

/-- **The short L-correction of `v 3`** with the extra piece of `CorrectedLAdjacentP.snoc_three` named: the last head. -/
theorem snoc_three_long (v : Word) (plus : Bool) :
    evenLPieces S pO pE aO aE (v ++ [Digit.three]) plus false =
      stdPiece (regOdo S pO pE (regsAt (stripTrailing Digit.three v)).1 true) (evenLInitOff (v ++ [Digit.three]) plus)
          (evenLInitAff (v ++ [Digit.three]) plus) ::
        ((evenLPieces S pO pE aO aE v plus true).map
            (moved (evenLInitOff (v ++ [Digit.three]) plus - start v plus true + evenOff v plus true)
              (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true + outerAff v plus true)) ++
          [JointRot.eHead S pO pE aO aE (v ++ [Digit.three]) plus (2 * (trailingCount Digit.three v + 1))]) := by
  obtain ⟨extra, h⟩ := CorrectedLAdjacentP.snoc_three S pO pE aO aE v plus true
  have tc : trailingCount Digit.three (v ++ [Digit.three]) = trailingCount Digit.three v + 1 := by
    rw [JointRot.trailingCount_snoc]; rfl
  have hlen : extra.length = 1 := by
    have e := congrArg List.length h
    simp only [List.length_cons, List.length_append, List.length_map, evenLPieces_length, eMid_length, tc,
      Bool.false_eq_true, ↓reduceIte] at e
    omega
  rcases extra with _ | ⟨e, _ | ⟨e', rest⟩⟩
  · simp at hlen
  · have g1 : (evenLPieces S pO pE aO aE (v ++ [Digit.three]) plus false).getLast? = some e := by
      rw [h, ← List.cons_append, List.getLast?_concat]
    have g2 : (evenLPieces S pO pE aO aE (v ++ [Digit.three]) plus false).getLast? =
        some (JointRot.eHead S pO pE aO aE (v ++ [Digit.three]) plus (2 * (trailingCount Digit.three v + 1))) := by
      rw [JointRot.evenLPieces_split, tc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show 2 * (trailingCount Digit.three v + 1 + 1) - 1 = 2 * (trailingCount Digit.three v + 1) + 1 by omega,
        List.range_succ (n := 2 * (trailingCount Digit.three v + 1)), List.map_append, List.map_singleton,
        ← List.append_assoc, List.getLast?_concat]
    have he := Option.some.inj (g1.symm.trans g2)
    rw [h, he]
  · simp at hlen

end

/-- The last letter of the stripped word is a `1`, so the L-correction is not the one of a power of `2`. -/
theorem not_double (v : Word) (hs1 : (stripTrailing Digit.three v).getLast? = some Digit.one) :
    (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two)) = false := by
  have hm : Digit.one ∈ stripTrailing Digit.three v := by
    rw [← List.dropLast_append_getLast? _ hs1]; simp
  rw [Bool.eq_false_iff]
  intro h
  rw [List.all_eq_true] at h
  exact absurd (of_decide_eq_true (h _ hm)) (by decide)

set_option maxHeartbeats 400000 in
/-- **The short L-correction of `v 3` is the alternate odometer of `v 3`** translated by `t` and changed by the affine factor
`α`, up to a constant, when the stripped word is not a power of `2`. -/
theorem lShort_ext_nd (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length)
    (hn : ¬ IsBase (v ++ [Digit.three]))
    (hnd : (stripTrailing Digit.three v).all (fun d => decide (d = Digit.two)) = false) (plus : Bool) :
    ∃ c : ℤ, ∀ y ∈ ((f (v ++ [Digit.three])).lEven plus false).dom,
      y - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) ∈ (f (v ++ [Digit.three])).aEven.dom ∧
      (f (v ++ [Digit.three])).aEven.val (y - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) =
        ((f (v ++ [Digit.three])).lEven plus false).val y +
          dotS (-(evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)) y + c := by
  have lu : (v ++ [Digit.three]).length < (v ++ [Digit.three] ++ [Digit.three]).length := by simp
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  obtain ⟨hJu, -⟩ := hg _ lu
  obtain ⟨hJv, -⟩ := hg v (lv.trans lu)
  obtain ⟨hdefv, hdefu⟩ := CorrectedAdjacentPCompat.defined v hn
  have hRu := (hJu.2.2.2.2 plus false hdefu).1
  have hconn := ConnectedL.connEvenL_of D hS hA f (v ++ [Digit.three]) (fun x hx => (hg x (hx.trans lu)).1)
    (fun x hx => (hg x (hx.trans lu)).2.2.1) plus false hdefu
  have hRG := ((hJu.2.2.1.2.1 hn).2.2.2 : RespectsPieces (f (v ++ [Digit.three])).aEven (aEP D f (v ++ [Digit.three])))
  have hRL := (hJv.2.2.2.2 plus true hdefv).1
  have hRL' := (hJv.2.2.2.2 (!plus) true hdefv).1
  obtain ⟨hEL, hEP⟩ := CorrectedLAdjacentP.entries D f v plus true
  obtain ⟨hEL', -⟩ := CorrectedLAdjacentP.entries D f v (!plus) true
  simp only [↓reduceIte] at hEL hEP hEL'
  have hcf : ∀ b : Bool, evenLPieces D.S (fun x => (below f (v ++ [Digit.three]) x).tOdd)
      (fun x => (below f (v ++ [Digit.three]) x).tEven) (fun x => (below f (v ++ [Digit.three]) x).aOdd)
      (fun x => (below f (v ++ [Digit.three]) x).aEven) v b true =
      evenLPieces D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven) (fun x => (below f v x).aOdd)
        (fun x => (below f v x).aEven) v b true := fun b =>
    CorrectedLAdjacentP.congr_family D.S _ _ _ _ _ _ _ _ v b true (fun x hx => by
      simp only [JointRot.below_of_lt f (v ++ [Digit.three]) x (hx.trans lv), JointRot.below_of_lt f v x hx, and_self])
  have hdouble := hnd
  refine CorrectedLQ.common_ext _ _ _ hRu hconn (JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _) _ _ (fun p hp => ?_)
  rw [snoc_three_long, hcf plus] at hp
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨X, hX, rfl⟩ | rfl
  · -- the first stem: the odd copy
    exact CorrectedLQ.transl_entry _ _ hRG _ _ (List.mem_of_getElem? hEP) _ _
      (by show _ = regOdo D.S _ _ (regsAt (v ++ [Digit.three])).1 true; rw [CorrectedLAdjacentP.regs_fst]; rfl)
      (by show evenLInitOff (v ++ [Digit.three]) plus = start v plus true + _; abel)
      (by show evenLInitAff (v ++ [Digit.three]) plus = startAff v plus true + _; abel)
      (fun _ _ _ => Set.notMem_empty _)
  · -- a piece of the elongated L-correction of `v`
    exact CorrectedLQ.transl_sub _ _ _ _ hRG hRL _ _ (List.mem_of_getElem? hEL) X _ hX _ _ rfl
      (by simp only [moved]; abel) (by simp only [moved]; abel)
      (fun x _ hx => by
        simp only [moved, Set.mem_setOf_eq] at hx
        rwa [show x - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) - evenOff v plus true =
          x - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true + evenOff v plus true) by abel])
  · -- the last head: the first head of the other sign
    have hX : JointRot.eHead D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
        (fun x => (below f v x).aOdd) (fun x => (below f v x).aEven) v (!plus) 0 ∈
        evenLPieces D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven) (fun x => (below f v x).aOdd)
          (fun x => (below f v x).aEven) v (!plus) true := by
      rw [JointRot.evenLPieces_split]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨0, by simp, rfl⟩
    obtain ⟨m1, m2⟩ := head_moved D.S (fun x => (below f (v ++ [Digit.three]) x).tOdd)
      (fun x => (below f (v ++ [Digit.three]) x).tEven) (fun x => (below f (v ++ [Digit.three]) x).aOdd)
      (fun x => (below f (v ++ [Digit.three]) x).aEven) v plus (2 * (trailingCount Digit.three v + 1))
    obtain ⟨c1, c2⟩ := column_end D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
      (fun x => (below f v x).aOdd) (fun x => (below f v x).aEven) v plus
    refine CorrectedLQ.transl_sub _ _ _ _ hRG hRL' _ _ (List.mem_of_getElem? hEL') _ _ hX
      (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) _ ?_ ?_ ?_ ?_
    · have s1 : stripTrailing Digit.three (v ++ [Digit.three]) = stripTrailing Digit.three v := by
        rw [JointRot.stripTrailing_snoc]; rfl
      unfold JointRot.eHead
      simp only [s1]
      cases hrr : (regsAt (stripTrailing Digit.three v)).1 with
      | none => rfl
      | some r =>
        have hrl : r.length < v.length := lt_of_lt_of_le (JointInduction.regsAt_lt _ r (Or.inl hrr))
          (JointRot.stripTrailing_length_le _ v)
        simp only [regOdo, JointRot.below_of_lt f (v ++ [Digit.three]) r (hrl.trans lv), JointRot.below_of_lt f v r hrl]
    · rw [m1]
      have e : (JointRot.eHead D.S (fun x => (below f (v ++ [Digit.three]) x).tOdd)
          (fun x => (below f (v ++ [Digit.three]) x).tEven) (fun x => (below f (v ++ [Digit.three]) x).aOdd)
          (fun x => (below f (v ++ [Digit.three]) x).aEven) v plus (2 * (trailingCount Digit.three v + 1))).off =
          (JointRot.eHead D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven) (fun x => (below f v x).aOdd)
            (fun x => (below f v x).aEven) v plus (2 * (trailingCount Digit.three v + 1))).off := rfl
      rw [e]
      calc _ = ((JointRot.eHead D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
              (fun x => (below f v x).aOdd) (fun x => (below f v x).aEven) v plus
              (2 * (trailingCount Digit.three v + 1))).off + evenOff v plus true) +
              (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) := by abel
        _ = _ := by rw [c1]
    · rw [m2]
      have e : (JointRot.eHead D.S (fun x => (below f (v ++ [Digit.three]) x).tOdd)
          (fun x => (below f (v ++ [Digit.three]) x).tEven) (fun x => (below f (v ++ [Digit.three]) x).aOdd)
          (fun x => (below f (v ++ [Digit.three]) x).aEven) v plus (2 * (trailingCount Digit.three v + 1))).aff =
          (JointRot.eHead D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven) (fun x => (below f v x).aOdd)
            (fun x => (below f v x).aEven) v plus (2 * (trailingCount Digit.three v + 1))).aff := rfl
      rw [e]
      calc _ = ((JointRot.eHead D.S (fun x => (below f v x).tOdd) (fun x => (below f v x).tEven)
              (fun x => (below f v x).aOdd) (fun x => (below f v x).aEven) v plus
              (2 * (trailingCount Digit.three v + 1))).aff + outerAff v plus true) +
              (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true) := by abel
        _ = _ := by rw [c2]
    · intro x _ _
      simp [JointRot.eHead, hdouble]

/-- `lShort_ext_nd` when the stripped word ends with a `1`. -/
theorem lShort_ext (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (f : Word → JSlice) (v : Word) (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length)
    (hn : ¬ IsBase (v ++ [Digit.three])) (hs1 : (stripTrailing Digit.three v).getLast? = some Digit.one) (plus : Bool) :
    ∃ c : ℤ, ∀ y ∈ ((f (v ++ [Digit.three])).lEven plus false).dom,
      y - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) ∈ (f (v ++ [Digit.three])).aEven.dom ∧
      (f (v ++ [Digit.three])).aEven.val (y - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) =
        ((f (v ++ [Digit.three])).lEven plus false).val y +
          dotS (-(evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)) y + c :=
  lShort_ext_nd D hS hA f v hg hn (not_double v hs1) plus

/-! ### The opposite copy -/

/-- The offset of the copy of `T(q_1)` opposite to `L^±` in `tOP` of `w`, from the slot of `L^±`. -/
def oppStd (w : Word) (plus : Bool) : Site :=
  if plus then p0Off w .q1DMinus - p0Off w .q1DPlus else p0Off w .q1DPlus - p0Off w .q1DMinus

theorem oppOff_eq (u : Word) (plus : Bool) :
    oppOff (u ++ [Digit.three]) plus = evenOff u plus false + oppStd (u ++ [Digit.three]) plus := by
  cases plus <;> cases h : W1Odd (u ++ [Digit.three]) <;> simp [oppOff, evenOff, oppStd, h] <;> abel

/-- **The opposite copy meets the short L-correction in its sub-copy `oppSub`** (a statement about sets): a site of the short
even L-correction of `u` whose translate by `-oppStd` lies in `T(q_1)` lies, after the offset of `oppSub` in `tEP` of `u`, in
the even register tile of `u`. After a `1` (then threes). -/
def OppSubStd : Prop :=
  ∀ u : Word, EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) →
    (stripTrailing Digit.three u).getLast? = some Digit.one → ∀ plus : Bool,
      ∀ y ∈ evenLCells u plus false, y - oppStd (u ++ [Digit.three]) plus ∈ evenTile u →
        y - oppStd (u ++ [Digit.three]) plus - q0Off u (oppSub plus) ∈
          (regOdo cellData (fun x => domOdo (oddTile x)) (fun x => domOdo (evenTile x)) (regsAt u).2 false).dom

/-- The index of the L entry `L^±` of `tOP` of `w`, and of the copy of `T(q_1)` opposite to it. -/
def lIdx (w : Word) (plus : Bool) : ℕ := if plus then (if W1Odd w then 2 else 3) else (if W1Odd w then 5 else 4)
def oIdx (w : Word) (plus : Bool) : ℕ := if plus then (if W1Odd w then 4 else 5) else (if W1Odd w then 3 else 2)

theorem tOP_opp (D : JointData) (f : Word → JSlice) (w : Word) (hl : w.dropLast.length < w.length)
    (h3 : w.getLast? = some Digit.three) (hr : (regsAt w).2 = some w.dropLast) (plus : Bool) :
    (tOP D f w)[oIdx w plus]? = some (stdPiece (f w.dropLast).tEven (oppOff w plus) (oppAff w plus)) := by
  obtain ⟨h1, h2⟩ := CorrectedLQ.tOP_getQ D f w hl h3 hr
  cases plus <;> cases ho : W1Odd w <;> simp only [oIdx, ho, Bool.false_eq_true, ↓reduceIte]
  · rw [(h2 ho).1]; simp [oppOff, oppAff, ho]
  · rw [(h1 ho).1]; simp [oppOff, oppAff, ho]
  · rw [(h2 ho).2]; simp [oppOff, oppAff, ho]
  · rw [(h1 ho).2]; simp [oppOff, oppAff, ho]

set_option maxHeartbeats 400000 in
/-- **The short L entry of `tOP` against the opposite copy of `T(q_1)`**, after `1 3^k 3` with `k ≥ 1`. -/
theorem opp_std (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hgeo : OppSubStd) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length) (hn : ¬ IsBase (v ++ [Digit.three]))
    (hs1 : (stripTrailing Digit.three v).getLast? = some Digit.one) (plus : Bool) :
    PairCompat (tOP D f (v ++ [Digit.three] ++ [Digit.three])) (lIdx (v ++ [Digit.three] ++ [Digit.three]) plus)
      (oIdx (v ++ [Digit.three] ++ [Digit.three]) plus) := by
  have lu : (v ++ [Digit.three]).length < (v ++ [Digit.three] ++ [Digit.three]).length := by simp
  have lv : v.length < (v ++ [Digit.three]).length := by simp
  obtain ⟨hJu, -⟩ := hg _ lu
  obtain ⟨hJv, -⟩ := hg v (lv.trans lu)
  obtain ⟨-, hdefu⟩ := CorrectedAdjacentPCompat.defined v hn
  have hru2 : (regsAt (v ++ [Digit.three])).2 = some v := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hru1⟩, -⟩ := JointRot.regs_some _ hn
  have hru : regsAt (v ++ [Digit.three]) = (some u1, some v) := Prod.ext hru1 hru2
  have hl1 : u1.length < (v ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hru1)
  have hrw : (regsAt (v ++ [Digit.three] ++ [Digit.three])).2 = some (v ++ [Digit.three] ++ [Digit.three]).dropLast := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  -- the L entry
  obtain ⟨hpE, -⟩ := CorrectedLAdjacentP.entries D f (v ++ [Digit.three]) plus false
  simp only [Bool.false_eq_true, ↓reduceIte] at hpE
  -- the opposite Q entry
  have hqE := tOP_opp D f (v ++ [Digit.three] ++ [Digit.three]) (by simp) (by simp) hrw plus
  rw [List.dropLast_concat] at hqE
  -- the L side
  obtain ⟨cL, hcL⟩ := lShort_ext D hS hA f v hg hn hs1 plus
  -- the Q side: the sub-copy and its translate
  have e2 : below f (v ++ [Digit.three]) v = f v := JointRot.below_of_lt f _ v lv
  have hRT := ((hJu.2.2.1.2.1 hn).2.1 : RespectsPieces (f (v ++ [Digit.three])).tEven (tEP D f (v ++ [Digit.three])))
  have hRG := ((hJu.2.2.1.2.1 hn).2.2.2 : RespectsPieces (f (v ++ [Digit.three])).aEven (aEP D f (v ++ [Digit.three])))
  have hY : stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus)) ∈
      tEP D f (v ++ [Digit.three]) := by
    cases plus <;> simp [tEP, tileEvenPieces, hru, regOdo, e2, oppSub]
  obtain ⟨cY, hcY⟩ := LTransport.transport_val _ _ hRT _ hY rfl (oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
    (oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)
  obtain ⟨-, hEQ⟩ := aEP_entries D f v u1 hru hl1 (!plus)
  obtain ⟨κ, hκ⟩ := CorrectedLQ.transl_entry _ _ hRG _
    { stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus)) with
      off := q0Off (v ++ [Digit.three]) (oppSub plus) + oppOff (v ++ [Digit.three] ++ [Digit.three]) plus
      aff := q0Aff (v ++ [Digit.three]) (oppSub plus) + oppAff (v ++ [Digit.three] ++ [Digit.three]) plus }
    (List.mem_of_getElem? hEQ)
    (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true))
    (outerAff (v ++ [Digit.three]) plus false + (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true))
    rfl (opp_off v plus) (opp_aff v plus) (fun _ _ _ => Set.notMem_empty _)
  -- the domains
  have hdL : ((f (v ++ [Digit.three])).lEven plus false).dom = evenLCells (v ++ [Digit.three]) plus false := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f _ hg _ lu hdefu plus false
    rwa [JointRot.below_of_lt f _ _ lu] at this
  have hdT : (f (v ++ [Digit.three])).tEven.dom = evenTile (v ++ [Digit.three]) :=
    CorrectedLQFam.tEven_dom D hS f _ hJu
  have hdTv : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJv
  have hs1u : (stripTrailing Digit.three (v ++ [Digit.three])).getLast? = some Digit.one := by
    rw [JointRot.stripTrailing_snoc]; exact hs1
  simp only [lIdx]
  intro p q hp hq
  rw [hpE, Option.some.injEq] at hp
  rw [hqE, Option.some.injEq] at hq
  subst hp hq
  refine ⟨κ - cY - cL - dotS (evenLInitAff (v ++ [Digit.three]) plus - startAff v plus true)
      (evenOff (v ++ [Digit.three]) plus false), fun x hx1 hx2 _ _ => ?_⟩
  have hy := (LTransport.mem_placed_std _ _ _ x).1 hx1
  have hq' := (LTransport.mem_placed_std _ _ _ x).1 hx2
  -- the overlap is in the sub-copy
  have e1 : x - evenOff (v ++ [Digit.three]) plus false - oppStd (v ++ [Digit.three] ++ [Digit.three]) plus =
      x - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus := by rw [oppOff_eq]; abel
  have hs := hgeo _ hdefu (by simpa using hn) hs1u plus _ (by rw [← hdL]; exact hy)
    (by rw [e1, ← hdT]; exact hq')
  rw [e1, hru2] at hs
  have hyY : x - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus ∈
      (stdPiece (f v).tEven (q0Off (v ++ [Digit.three]) (oppSub plus)) (q0Aff (v ++ [Digit.three]) (oppSub plus))).placed := by
    rw [LTransport.mem_placed_std, hdTv]; simpa [regOdo, domOdo] using hs
  have a := hcY x hyY
  have b := (hκ x ((CorrectedLQFam.mem_placed_mv _ _ _ x).2 hyY) (Set.notMem_empty _)).2
  have c := (hcL _ hy).2
  have ey : x - evenOff (v ++ [Digit.three]) plus false - (evenLInitOff (v ++ [Digit.three]) plus - start v plus true) =
      x - (evenOff (v ++ [Digit.three]) plus false + (evenLInitOff (v ++ [Digit.three]) plus - start v plus true)) := by
    abel
  rw [ey] at c
  simp only [pieceVal, stdPiece] at a b c ⊢
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at a b c ⊢
  linarith

end FLatticePaper.Tiles.CorrectedLQOppStd
