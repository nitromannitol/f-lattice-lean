import FLatticePaper.Tiles.LStepK
import FLatticePaper.Tiles.LSidesEvenV
import FLatticePaper.Tiles.SwapVacuousV27
import FLatticePaper.Tiles.LPiecesGeneric

/-! # The even L-corrections at the double prefix, one level up

At `w = 2^(t+1) 3^k` (`pre = 2^(t+1)`, `W_1` even) the pieces of the even L-correction of either sign are the `k+1` stems, the
bridge (for `+` only), the enlarged piece and the heads (`shapeL`, `evenPs_double`). From `3^k` to `3^(k+1)` the decomposition is
the new first stem, then the decomposition at `3^k` translated by one vector (with one change of the affine factors; both are `0`
for `+`), then two new heads (`shape_succ`): the offset of the first copy moves by `v_{p,1}` (`+`) or `2 v_{p,2}` (`-`) in the
frame of the child (`init_off_succ`), and the coefficients of all pieces but the first stem move by `K_1`. The new stem is a lattice
translate of the next one (the first period of the odd tile of `2^t`, `stem_pair`), the new heads of the head before them (the
second period of its alternate tile, `head_pair`). So, given the separations of the new pieces (`BaseStepSepInput`), the pieces at
`3^(k+1)` agree once those at `3^k` do (`double_step`, by `LStepK.step_agree`), and by induction on `k` from `k = 0`
(`prefix_agree`). -/

namespace FLatticePaper.Tiles.LStepDouble

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt regOdo WeakData)
open FLatticePaper.Tiles.SurgicalAlt (AltCoeff)
open FLatticePaper.Tiles.JointGlue (pieceVal PiecesAgree PiecesCovered)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.LTransport (mvx)
open FLatticePaper.Tiles.LSidesEvenK (wk wk_trailing)
open FLatticePaper.Tiles.LSidesEvenV (eA eB eU eV lv_p1DPlus lv_p1DMinus lv_vP2 lv_aDPlus lv_aDMinus lv_aP2)

/-! ### Coefficients -/

theorem altOff_add (w : Word) (a b : AltCoeff) : altOff w (a + b) = altOff w a + altOff w b := by
  unfold altOff SurgicalAlt.coeffOff
  ext <;> simp <;> ring

theorem altAff_add (w : Word) (a b : AltCoeff) : altAff w (a + b) = altAff w a + altAff w b := by
  unfold altAff SurgicalAlt.coeffAffine
  ext <;> simp <;> ring

/-- The coefficient of the bridge and the enlarged piece at `3^k`. -/
def cBf (plus : Bool) (k : ℕ) : AltCoeff := (k : ℤ) • (evenKCoeff false plus true).1 + (evenKCoeff false plus true).2.1

/-- The coefficient of head `i` at `3^k`. -/
def hcf (plus : Bool) (k i : ℕ) : AltCoeff :=
  cBf plus k + (evenKCoeff false plus true).2.2.1 + ((i : ℤ) + 1) • (evenKCoeff false plus true).2.2.2

theorem cBf_succ (plus : Bool) (k : ℕ) : cBf plus (k + 1) = cBf plus k + (evenKCoeff false plus true).1 := by
  unfold cBf
  rw [Nat.cast_succ, add_smul, one_smul]
  abel

theorem hcf_ksucc (plus : Bool) (k i : ℕ) : hcf plus (k + 1) i = hcf plus k i + (evenKCoeff false plus true).1 := by
  unfold hcf
  rw [cBf_succ]
  abel

theorem hcf_isucc (plus : Bool) (k i : ℕ) : hcf plus k (i + 1) = hcf plus k i + (evenKCoeff false plus true).2.2.2 := by
  unfold hcf
  rw [Nat.cast_succ, add_smul ((i : ℤ) + 1) 1, one_smul]
  abel

theorem K1_off (P : Word) (plus : Bool) : altOff P (evenKCoeff false plus true).1 = if plus then -vP1 P else vP1 P := by
  cases plus <;> ext <;> simp [altOff, SurgicalAlt.coeffOff, evenKCoeff]

theorem K1_aff (P : Word) (plus : Bool) : altAff P (evenKCoeff false plus true).1 = 0 := by
  cases plus <;> ext <;> simp [altAff, SurgicalAlt.coeffAffine, evenKCoeff]

theorem K4_off (P : Word) (plus : Bool) :
    altOff P (evenKCoeff false plus true).2.2.2 = if plus then vP2 P else -vP2 P := by
  cases plus <;> ext <;> simp [altOff, SurgicalAlt.coeffOff, evenKCoeff]

theorem K4_aff (P : Word) (plus : Bool) :
    altAff P (evenKCoeff false plus true).2.2.2 = if plus then aP2 P else -aP2 P := by
  cases plus <;> ext <;> simp [altAff, SurgicalAlt.coeffAffine, evenKCoeff, aP2, offsetA]

/-! ### The decomposition at the double prefix -/

/-- Stem `j`. -/
def stemF (R : PartialOdometer) (P : Word) (o0 a0 : Site) (plus : Bool) (j : ℕ) : Piece :=
  stdPiece R (o0 + altOff P ((j : ℤ) • (evenKCoeff false plus true).1)) (a0 + altAff P ((j : ℤ) • (evenKCoeff false plus true).1))

/-- Head `i` at `3^k`; the first head is exempt at the points of the near stair set in the last stem. -/
def headF (R H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 : Site) (plus : Bool) (i : ℕ) : Piece :=
  { odo := H, off := o0 + altOff P (hcf plus k i), aff := a0 + altAff P (hcf plus k i),
    exc := if true && i == 0 then
      {x | x - (o0 + altOff P (hcf plus k 0)) + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (P.length : ℤ) + 1) ∧
        x ∈ R.dom.image (· + (o0 + altOff P ((k : ℤ) • (evenKCoeff false plus true).1)))} else ∅ }

/-- The bridge (for `+` only). -/
def bridgeL (B : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 : Site) (plus : Bool) : List Piece :=
  if true && (!false && !plus) then [] else [stdPiece B (o0 + altOff P (cBf plus k)) (a0 + altAff P (cBf plus k))]

/-- The enlarged piece. -/
def enlL (P : Word) (k : ℕ) (o0 a0 : Site) (plus : Bool) : List Piece :=
  if true then [stdPiece enlOdo (o0 + altOff P (cBf plus k) + ((1 : ℤ), (1 : ℤ))) (a0 + altAff P (cBf plus k))] else []

/-- The number of heads. -/
def nhf (k : ℕ) (elong : Bool) : ℕ := 2 * (k + 1) - (if elong then 0 else 1)

theorem nhf_pos (k : ℕ) (elong : Bool) : 0 < nhf k elong := by
  unfold nhf; split_ifs <;> omega

theorem nhf_succ (k : ℕ) (elong : Bool) : nhf (k + 1) elong = nhf k elong + 1 + 1 := by
  unfold nhf; split_ifs <;> omega

/-- The decomposition of the even L-correction at the double prefix `P`, `3^k`, with first offset `o0` and affine factor `a0`. -/
def shapeL (R B H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 : Site) (plus elong : Bool) : List Piece :=
  (List.range (k + 1)).map (stemF R P o0 a0 plus) ++ bridgeL B P k o0 a0 plus ++ enlL P k o0 a0 plus ++
    (List.range (nhf k elong)).map (headF R H P k o0 a0 plus)

/-- The definition, at a prefix in `2` alone with `W_1` even. -/
theorem shape_eq (S : WeakData) (pO pE aO aE : Word → PartialOdometer) (w : Word) (plus elong : Bool) (pre : Word) (k : ℕ)
    (hpre : stripTrailing Digit.three w = pre) (hk : trailingCount Digit.three w = k) (hW : W1Odd w = false)
    (hs2 : decide (pre.getLast? = some Digit.two) = true)
    (hdbl : (!pre.isEmpty && pre.all (fun d => decide (d = Digit.two))) = true) :
    evenLPieces S pO pE aO aE w plus elong =
      shapeL (regOdo S pO pE (regsAt pre).1 true) (regOdo S pO pE (regsAt pre).2 false) (regOdo S aO aE (regsAt pre).1 true)
        pre k (evenLInitOff w plus) (evenLInitAff w plus) plus elong := by
  unfold evenLPieces
  simp only [hpre, hk, hW, hs2, hdbl]
  rfl

theorem trail0 (t : ℕ) : trailingCount Digit.three (List.replicate (t + 1) Digit.two) = 0 := by
  simp [trailingCount]

theorem w1_two (t : ℕ) : W1Odd (List.replicate (t + 1) Digit.two) = false := by
  simp [W1Odd, phase, List.count_replicate]

theorem w1_wk (t k : ℕ) : W1Odd (wk (List.replicate (t + 1) Digit.two) k) = false :=
  (JointRot.W1Odd_append_replicate _ k Digit.three (by decide)).trans (w1_two t)

theorem s2_two (t : ℕ) : decide ((List.replicate (t + 1) Digit.two).getLast? = some Digit.two) = true := by
  rw [List.replicate_succ']
  simp

theorem dbl_two (t : ℕ) :
    (!(List.replicate (t + 1) Digit.two).isEmpty &&
      (List.replicate (t + 1) Digit.two).all (fun d => decide (d = Digit.two))) = true := by
  have hall : (List.replicate (t + 1) Digit.two).all (fun d => decide (d = Digit.two)) = true :=
    List.all_eq_true.2 (fun x hx => by simp [List.eq_of_mem_replicate hx])
  rw [hall]
  rfl

theorem regs1 (t : ℕ) : (regsAt (List.replicate (t + 1) Digit.two)).1 = some (List.replicate t Digit.two) := by
  have := SwapVacuousV27.regsAt_rep_two_fst [] t
  simpa using this

theorem regs2 (t : ℕ) : (regsAt (List.replicate (t + 1) Digit.two)).2 = none := by
  have h := SwapVacuousV27.regsAt_rep_two_snd [] (t + 1)
  rw [List.nil_append] at h
  rw [h]
  rfl

/-- **The even L-corrections at `2^(t+1) 3^k`**, with the registers of the family. -/
theorem evenPs_double (D : JointData) (f : Word → JSlice) (t k : ℕ) (plus elong : Bool) :
    LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong =
      shapeL (f (List.replicate t Digit.two)).tOdd D.S.oneO (f (List.replicate t Digit.two)).aOdd
        (List.replicate (t + 1) Digit.two) k (evenLInitOff (wk (List.replicate (t + 1) Digit.two) k) plus)
        (evenLInitAff (wk (List.replicate (t + 1) Digit.two) k) plus) plus elong := by
  obtain ⟨hk, hpre⟩ := wk_trailing _ (trail0 t) k
  have hlt : (List.replicate t Digit.two).length < (wk (List.replicate (t + 1) Digit.two) k).length := by
    simp only [wk, List.length_append, List.length_replicate]; omega
  show evenLPieces D.S _ _ _ _ _ plus elong = _
  rw [shape_eq D.S _ _ _ _ _ plus elong _ k hpre hk (w1_wk t k) (s2_two t) (dbl_two t), regs1 t, regs2 t]
  simp only [regOdo, JointRot.below_of_lt f _ _ hlt]

/-! ### One level up -/

theorem init_off_succ (P : Word) (h0 : trailingCount Digit.three P = 0) (hW : W1Odd P = false) (k : ℕ) (plus : Bool) :
    evenLInitOff (wk P (k + 1)) plus = evenLInitOff (wk P k) plus + (if plus then eA P else (2 : ℤ) • eB P) := by
  cases plus
  · show q0Off (wk P (k + 1)) .p1DMinus + vP2 (wk P (k + 1)) = q0Off (wk P k) .p1DMinus + vP2 (wk P k) + (2 : ℤ) • eB P
    rw [lv_p1DMinus P h0, lv_p1DMinus P h0, lv_vP2 P h0, lv_vP2 P h0, hW]
    show 0 + eV P + ((2 * (k + 1) : ℕ) : ℤ) • eB P + eB P = 0 + eV P + ((2 * k : ℕ) : ℤ) • eB P + eB P + (2 : ℤ) • eB P
    rw [show ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 2 by push_cast; ring, add_smul]
    abel
  · show q0Off (wk P (k + 1)) .p1DPlus = q0Off (wk P k) .p1DPlus + eA P
    rw [lv_p1DPlus P h0, lv_p1DPlus P h0, hW]
    show eU P + (((k + 1 : ℕ) : ℤ)) • eA P = eU P + (k : ℤ) • eA P + eA P
    rw [Nat.cast_succ, add_smul, one_smul]
    abel

theorem init_aff_succ (P : Word) (h0 : trailingCount Digit.three P = 0) (k : ℕ) (plus : Bool) :
    evenLInitAff (wk P (k + 1)) plus = evenLInitAff (wk P k) plus + (if plus then 0 else (2 : ℤ) • aP2 P) := by
  cases plus
  · show q0Aff (wk P (k + 1)) .p1DMinus + aP2 (wk P (k + 1)) = q0Aff (wk P k) .p1DMinus + aP2 (wk P k) + (2 : ℤ) • aP2 P
    rw [lv_aDMinus P h0, lv_aDMinus P h0, lv_aP2 P h0, lv_aP2 P h0,
      show ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 2 by push_cast; ring, add_smul]
    abel
  · show q0Aff (wk P (k + 1)) .p1DPlus = q0Aff (wk P k) .p1DPlus + 0
    rw [lv_aDPlus P h0, lv_aDPlus P h0, add_zero]

theorem mvx_std (R : PartialOdometer) (o a T da : Site) : mvx T da (stdPiece R o a) = stdPiece R (o + T) (a + da) := by
  have e : {y : Site | y - T ∈ (∅ : Set Site)} = ∅ := by ext y; simp
  simp only [mvx, stdPiece, e]

theorem std_eq (R : PartialOdometer) (o o' a a' : Site) (h1 : o = o') (h2 : a = a') : stdPiece R o a = stdPiece R o' a' := by
  subst h1 h2; rfl

theorem piece_ext {p q : Piece} (h1 : p.odo = q.odo) (h2 : p.off = q.off) (h3 : p.aff = q.aff) (h4 : p.exc = q.exc) :
    p = q := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only [Piece.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

theorem mem_img (s : Finset Site) (v y : Site) : y ∈ s.image (· + v) ↔ y - v ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨y - v, h, by simp⟩

theorem stem_shift (R : PartialOdometer) (P : Word) (o0 a0 δ δa : Site) (plus : Bool) (j : ℕ) :
    stemF R P (o0 + δ) (a0 + δa) plus (j + 1) =
      mvx (δ + altOff P (evenKCoeff false plus true).1) (δa + altAff P (evenKCoeff false plus true).1)
        (stemF R P o0 a0 plus j) := by
  unfold stemF
  rw [mvx_std]
  exact std_eq _ _ _ _ _ (by rw [Nat.cast_succ, add_smul, one_smul, altOff_add]; abel)
    (by rw [Nat.cast_succ, add_smul, one_smul, altAff_add]; abel)

theorem bridge_shift (B : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 δ δa : Site) (plus : Bool) :
    bridgeL B P (k + 1) (o0 + δ) (a0 + δa) plus =
      (bridgeL B P k o0 a0 plus).map
        (mvx (δ + altOff P (evenKCoeff false plus true).1) (δa + altAff P (evenKCoeff false plus true).1)) := by
  cases plus
  · rfl
  · show [stdPiece B (o0 + δ + altOff P (cBf true (k + 1))) (a0 + δa + altAff P (cBf true (k + 1)))] =
      [mvx _ _ (stdPiece B (o0 + altOff P (cBf true k)) (a0 + altAff P (cBf true k)))]
    rw [mvx_std, cBf_succ, altOff_add, altAff_add]
    exact congrArg (fun p => [p]) (std_eq _ _ _ _ _ (by abel) (by abel))

theorem enl_shift (P : Word) (k : ℕ) (o0 a0 δ δa : Site) (plus : Bool) :
    enlL P (k + 1) (o0 + δ) (a0 + δa) plus =
      (enlL P k o0 a0 plus).map
        (mvx (δ + altOff P (evenKCoeff false plus true).1) (δa + altAff P (evenKCoeff false plus true).1)) := by
  show [stdPiece enlOdo (o0 + δ + altOff P (cBf plus (k + 1)) + ((1 : ℤ), (1 : ℤ))) (a0 + δa + altAff P (cBf plus (k + 1)))] =
    [mvx _ _ (stdPiece enlOdo (o0 + altOff P (cBf plus k) + ((1 : ℤ), (1 : ℤ))) (a0 + altAff P (cBf plus k)))]
  rw [mvx_std, cBf_succ, altOff_add, altAff_add]
  exact congrArg (fun p => [p]) (std_eq _ _ _ _ _ (by abel) (by abel))

theorem head_shift (R H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 δ δa : Site) (plus : Bool) (i : ℕ) :
    headF R H P (k + 1) (o0 + δ) (a0 + δa) plus i =
      mvx (δ + altOff P (evenKCoeff false plus true).1) (δa + altAff P (evenKCoeff false plus true).1)
        (headF R H P k o0 a0 plus i) := by
  refine piece_ext rfl ?_ ?_ ?_
  · show o0 + δ + altOff P (hcf plus (k + 1) i) =
      o0 + altOff P (hcf plus k i) + (δ + altOff P (evenKCoeff false plus true).1)
    rw [hcf_ksucc, altOff_add]
    abel
  · show a0 + δa + altAff P (hcf plus (k + 1) i) =
      a0 + altAff P (hcf plus k i) + (δa + altAff P (evenKCoeff false plus true).1)
    rw [hcf_ksucc, altAff_add]
    abel
  · show (if (true && i == 0) = true then _ else _) =
      {y | y - (δ + altOff P (evenKCoeff false plus true).1) ∈ (if (true && i == 0) = true then _ else _)}
    by_cases hc : (true && i == 0) = true
    · rw [if_pos hc, if_pos hc]
      ext y
      simp only [Set.mem_setOf_eq, mem_img]
      have e1 : y - (o0 + δ + altOff P (hcf plus (k + 1) 0)) =
          y - (δ + altOff P (evenKCoeff false plus true).1) - (o0 + altOff P (hcf plus k 0)) := by
        rw [hcf_ksucc, altOff_add]
        abel
      have e2 : y - (o0 + δ + altOff P (((k + 1 : ℕ) : ℤ) • (evenKCoeff false plus true).1)) =
          y - (δ + altOff P (evenKCoeff false plus true).1) - (o0 + altOff P ((k : ℤ) • (evenKCoeff false plus true).1)) := by
        rw [Nat.cast_succ, add_smul, one_smul, altOff_add]
        abel
      rw [e1, e2]
    · rw [if_neg hc, if_neg hc]
      ext y
      simp

/-- Lists of stems, two middle lists and heads, one level up. -/
theorem shift_list (gS gS' gH gH' : ℕ → Piece) (mB mB' mE mE' : List Piece) (k nh nh' : ℕ) (T da : Site)
    (hS : ∀ j, gS' (j + 1) = mvx T da (gS j)) (hB : mB' = mB.map (mvx T da)) (hE : mE' = mE.map (mvx T da))
    (hH : ∀ i, gH' i = mvx T da (gH i)) (hn : nh' = nh + 1 + 1) :
    (List.range (k + 1 + 1)).map gS' ++ mB' ++ mE' ++ (List.range nh').map gH' =
      gS' 0 :: (((List.range (k + 1)).map gS ++ mB ++ mE ++ (List.range nh).map gH).map (mvx T da) ++
        [gH' nh, gH' (nh + 1)]) := by
  subst hn hB hE
  have e1 : (List.range (k + 1 + 1)).map gS' = gS' 0 :: ((List.range (k + 1)).map gS).map (mvx T da) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun j _ => hS j)
  have e3 : (List.range nh).map gH' = ((List.range nh).map gH).map (mvx T da) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => hH i)
  have e2 : (List.range (nh + 1 + 1)).map gH' = ((List.range nh).map gH).map (mvx T da) ++ [gH' nh, gH' (nh + 1)] := by
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, e3]
    simp
  rw [e1, e2]
  simp only [List.map_append, List.append_assoc, List.cons_append]

/-- **The decomposition one level up**: the new first stem, the decomposition at `3^k` moved, the two new heads. -/
theorem shape_succ (R B H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 δ δa : Site) (plus elong : Bool) :
    shapeL R B H P (k + 1) (o0 + δ) (a0 + δa) plus elong =
      stemF R P (o0 + δ) (a0 + δa) plus 0 ::
        ((shapeL R B H P k o0 a0 plus elong).map
            (mvx (δ + altOff P (evenKCoeff false plus true).1) (δa + altAff P (evenKCoeff false plus true).1)) ++
          [headF R H P (k + 1) (o0 + δ) (a0 + δa) plus (nhf k elong),
            headF R H P (k + 1) (o0 + δ) (a0 + δa) plus (nhf k elong + 1)]) := by
  unfold shapeL
  exact shift_list _ _ _ _ _ _ _ _ k (nhf k elong) (nhf (k + 1) elong) _ _ (stem_shift R P o0 a0 δ δa plus)
    (bridge_shift B P k o0 a0 δ δa plus) (enl_shift P k o0 a0 δ δa plus) (head_shift R H P k o0 a0 δ δa plus)
    (nhf_succ k elong)

theorem shape_first (R B H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 : Site) (plus elong : Bool) :
    (shapeL R B H P k o0 a0 plus elong)[0]? = some (stemF R P o0 a0 plus 0) := by
  unfold shapeL
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
    List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some]

theorem last_append_map (X : List Piece) (g : ℕ → Piece) (n : ℕ) (hn : 0 < n) :
    (X ++ (List.range n).map g)[(X ++ (List.range n).map g).length - 1]? = some (g (n - 1)) := by
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range]; omega),
    List.getElem?_map,
    List.getElem?_range (by simp only [List.length_append, List.length_map, List.length_range]; omega), Option.map_some]
  exact congrArg (fun i => some (g i)) (by simp only [List.length_append, List.length_map, List.length_range]; omega)

theorem shape_last (R B H : PartialOdometer) (P : Word) (k : ℕ) (o0 a0 : Site) (plus elong : Bool) :
    (shapeL R B H P k o0 a0 plus elong)[(shapeL R B H P k o0 a0 plus elong).length - 1]? =
      some (headF R H P k o0 a0 plus (nhf k elong - 1)) := by
  unfold shapeL
  exact last_append_map _ _ _ (nhf_pos k elong)

/-! ### The agreement of the new pieces with their neighbours -/

theorem pair_agree (R : PartialOdometer) (p q : Piece) (v b : Site) (c : ℤ)
    (hc : ∀ x, x ∈ R.dom → x + v ∈ R.dom → R.val (x + v) - R.val x - dotS b x = c)
    (hp : p.odo = R) (hq : q.odo = R) (hoff : q.off = p.off + v) (haff : q.aff = p.aff + b) (y : Site)
    (h1 : y ∈ p.placed) (h2 : y ∈ q.placed) : pieceVal p y = pieceVal q y + (c - dotS b q.off) := by
  obtain ⟨po, pf, pa, pe⟩ := p
  obtain ⟨qo, qf, qa, qe⟩ := q
  simp only at hp hq hoff haff
  subst hp hq hoff haff
  exact LTransport.chain_agree _ pf pa v b c hc y h1 h2

theorem stem_compat (R : PartialOdometer) (P : Word) (plus : Bool) (h : TileTranslation R (vP1 P) (vP2 P) (aP2 P)) :
    ∃ c : ℤ, ∀ x, x ∈ R.dom → x + altOff P (evenKCoeff false plus true).1 ∈ R.dom →
      R.val (x + altOff P (evenKCoeff false plus true).1) - R.val x - dotS (altAff P (evenKCoeff false plus true).1) x = c := by
  rw [K1_off, K1_aff]
  obtain ⟨c, hc⟩ := LPiecesGeneric.compat_v1 _ _ _ _ h
  cases plus
  · exact ⟨c, hc⟩
  · have := LPiecesGeneric.compat_neg _ _ _ c hc
    rw [neg_zero] at this
    exact ⟨_, this⟩

theorem head_compat (H : PartialOdometer) (P : Word) (plus : Bool) (h : LatticeSelfCompatible H (vP2 P) (aP2 P)) :
    ∃ c : ℤ, ∀ x, x ∈ H.dom → x + altOff P (evenKCoeff false plus true).2.2.2 ∈ H.dom →
      H.val (x + altOff P (evenKCoeff false plus true).2.2.2) - H.val x -
        dotS (altAff P (evenKCoeff false plus true).2.2.2) x = c := by
  rw [K4_off, K4_aff]
  exact LPiecesGeneric.compat_sign _ _ _ plus (LPiecesGeneric.compat_of_lsc _ _ _ h)

theorem stem_pair (R : PartialOdometer) (P : Word) (o a : Site) (plus : Bool)
    (hc : ∃ c : ℤ, ∀ x, x ∈ R.dom → x + altOff P (evenKCoeff false plus true).1 ∈ R.dom →
      R.val (x + altOff P (evenKCoeff false plus true).1) - R.val x - dotS (altAff P (evenKCoeff false plus true).1) x = c)
    (j : ℕ) :
    ∃ c : ℤ, ∀ y ∈ (stemF R P o a plus j).placed, y ∈ (stemF R P o a plus (j + 1)).placed →
      pieceVal (stemF R P o a plus j) y = pieceVal (stemF R P o a plus (j + 1)) y + c := by
  obtain ⟨c, hc⟩ := hc
  have hoff : (stemF R P o a plus (j + 1)).off = (stemF R P o a plus j).off + altOff P (evenKCoeff false plus true).1 := by
    show o + altOff P (((j + 1 : ℕ) : ℤ) • _) = o + altOff P ((j : ℤ) • _) + _
    rw [Nat.cast_succ, add_smul, one_smul, altOff_add]
    abel
  have haff : (stemF R P o a plus (j + 1)).aff = (stemF R P o a plus j).aff + altAff P (evenKCoeff false plus true).1 := by
    show a + altAff P (((j + 1 : ℕ) : ℤ) • _) = a + altAff P ((j : ℤ) • _) + _
    rw [Nat.cast_succ, add_smul, one_smul, altAff_add]
    abel
  exact ⟨_, fun y h1 h2 => pair_agree R _ _ _ _ c hc rfl rfl hoff haff y h1 h2⟩

theorem head_pair (R H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site) (plus : Bool)
    (hc : ∃ c : ℤ, ∀ x, x ∈ H.dom → x + altOff P (evenKCoeff false plus true).2.2.2 ∈ H.dom →
      H.val (x + altOff P (evenKCoeff false plus true).2.2.2) - H.val x -
        dotS (altAff P (evenKCoeff false plus true).2.2.2) x = c)
    (i : ℕ) :
    ∃ c : ℤ, ∀ y ∈ (headF R H P k o a plus (i + 1)).placed, y ∈ (headF R H P k o a plus i).placed →
      pieceVal (headF R H P k o a plus (i + 1)) y = pieceVal (headF R H P k o a plus i) y + c := by
  obtain ⟨c, hc⟩ := hc
  have hoff : (headF R H P k o a plus (i + 1)).off =
      (headF R H P k o a plus i).off + altOff P (evenKCoeff false plus true).2.2.2 := by
    show o + altOff P (hcf plus k (i + 1)) = o + altOff P (hcf plus k i) + _
    rw [hcf_isucc, altOff_add]
    abel
  have haff : (headF R H P k o a plus (i + 1)).aff =
      (headF R H P k o a plus i).aff + altAff P (evenKCoeff false plus true).2.2.2 := by
    show a + altAff P (hcf plus k (i + 1)) = a + altAff P (hcf plus k i) + _
    rw [hcf_isucc, altAff_add]
    abel
  refine ⟨-(c - dotS (altAff P (evenKCoeff false plus true).2.2.2) (headF R H P k o a plus (i + 1)).off), fun y h1 h2 => ?_⟩
  have := pair_agree H _ _ _ _ c hc rfl rfl hoff haff y h2 h1
  linarith

/-! ### The step -/

/-- **The separations of the new pieces at the double prefix** (numerically checked for `t, k ≤ 4`, both signs and lengths):
at `w = 2^(t+1) 3^(k+1)`, with `N` the number of pieces at `2^(t+1) 3^k`, the first stem (index `0`) meets no piece of index
`≥ 2` outside its exceptional points; where the first new head (index `N + 1`) meets a piece of index `1, …, N` outside its
exceptional points, it lies in the piece of index `N` (the last head carried over), outside its exceptional points; the second new
head (index `N + 2`) meets no piece of index `≤ N`. -/
def BaseStepSepInput (D : JointData) : Prop :=
  D.S = WeakStepPaper.paperS → D.altBase = SurgicalAlt.PaperAltBaseCond →
    ∀ (f : Word → JSlice) (t k : ℕ) (plus elong : Bool),
      GoodBelow D f (wk (List.replicate (t + 1) Digit.two) (k + 1)).length →
      (∀ (i : ℕ) (p q : Piece) (x : Site), 2 ≤ i →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[0]? = some p →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[i]? = some q →
          x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → False) ∧
      (∀ (i : ℕ) (p q r : Piece) (x : Site), 1 ≤ i →
          i ≤ (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong).length →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[
            (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong).length + 1]? = some p →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[i]? = some q →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[
            (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong).length]? = some r →
          x ∈ p.placed → x ∈ q.placed → x ∉ q.exc → x ∈ r.placed ∧ x ∉ r.exc) ∧
      (∀ (i : ℕ) (p q : Piece) (x : Site),
          i ≤ (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong).length →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[
            (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong).length + 2]? = some p →
          (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong)[i]? = some q →
          x ∈ p.placed → x ∉ q.placed)

/-- **One level up at the double prefix.** -/
theorem double_step (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hsep : BaseStepSepInput D) (f : Word → JSlice) (t k : ℕ) (plus elong : Bool)
    (hg : GoodBelow D f (wk (List.replicate (t + 1) Digit.two) (k + 1)).length) (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong) κ) :
    ∃ κ' : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) (k + 1)) plus elong) κ' := by
  have hcov : PiecesCovered (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong) :=
    JointGlue.evenLPieces_covered _ _ _ _ _ _ _ _
  obtain ⟨sep1, sep2, sep3⟩ := hsep hS hA f t k plus elong hg
  have hu : (List.replicate t Digit.two).length < (wk (List.replicate (t + 1) Digit.two) (k + 1)).length := by
    simp only [wk, List.length_append, List.length_replicate]; omega
  have hp : (parentsAt (List.replicate (t + 1) Digit.two)).odd = StandardClause.fracOdd (List.replicate t Digit.two) :=
    (WeakStepAssembly.regsAt_parents _).1 _ (regs1 t)
  have htt : TileTranslation (f (List.replicate t Digit.two)).tOdd (vP1 (List.replicate (t + 1) Digit.two))
      (vP2 (List.replicate (t + 1) Digit.two)) (aP2 (List.replicate (t + 1) Digit.two)) := by
    simp only [vP1, vP2, aP2, hp]; exact (hg _ hu).2.2.1.1
  have hal : LatticeSelfCompatible (f (List.replicate t Digit.two)).aOdd (vP2 (List.replicate (t + 1) Digit.two))
      (aP2 (List.replicate (t + 1) Digit.two)) := by
    simp only [vP2, aP2, hp]; exact (hg _ hu).2.2.2.2.2.1.2
  rw [evenPs_double] at hag hcov
  rw [evenPs_double D f t (k + 1), init_off_succ _ (trail0 t) (w1_two t) k plus, init_aff_succ _ (trail0 t) k plus,
    shape_succ] at sep1
  rw [evenPs_double D f t k, evenPs_double D f t (k + 1), init_off_succ _ (trail0 t) (w1_two t) k plus,
    init_aff_succ _ (trail0 t) k plus, shape_succ] at sep2 sep3
  rw [evenPs_double D f t (k + 1), init_off_succ _ (trail0 t) (w1_two t) k plus, init_aff_succ _ (trail0 t) k plus,
    shape_succ]
  obtain ⟨m, hm⟩ : ∃ m, nhf k elong = m + 1 := ⟨nhf k elong - 1, by have := nhf_pos k elong; omega⟩
  rw [hm] at sep1 sep2 sep3 ⊢
  have hpl := shape_last (f (List.replicate t Digit.two)).tOdd D.S.oneO (f (List.replicate t Digit.two)).aOdd
    (List.replicate (t + 1) Digit.two) k (evenLInitOff (wk (List.replicate (t + 1) Digit.two) k) plus)
    (evenLInitAff (wk (List.replicate (t + 1) Digit.two) k) plus) plus elong
  rw [hm, Nat.add_sub_cancel] at hpl
  obtain ⟨cS, hcS⟩ := stem_pair _ _ _ _ plus (stem_compat _ _ plus htt) 0
  obtain ⟨c1, hc1⟩ := head_pair (f (List.replicate t Digit.two)).tOdd _ _ (k + 1) _ _ plus (head_compat _ _ plus hal) m
  obtain ⟨c2, hc2⟩ := head_pair (f (List.replicate t Digit.two)).tOdd _ _ (k + 1) _ _ plus (head_compat _ _ plus hal) (m + 1)
  refine LStepK.step_agree _ κ hag hcov _ _ _ _ _ _ _ (shape_first _ _ _ _ _ _ _ _ _) hpl cS ?_ c1 ?_ c2 hc2 sep1 sep2 sep3
  · intro y hy h1 _
    rw [← stem_shift] at h1 ⊢
    exact hcS y hy h1
  · intro y hy h1 _
    rw [← head_shift] at h1 ⊢
    exact hc1 y hy h1

/-- **The even L-corrections at `2^(t+1) 3^k` agree for every `k`**, from `k = 0`. -/
theorem prefix_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hsep : BaseStepSepInput D) (plus elong : Bool)
    (h0 : ∀ (f : Word → JSlice) (t : ℕ), GoodBelow D f (List.replicate (t + 1) Digit.two).length →
      ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (List.replicate (t + 1) Digit.two) plus elong) κ)
    (f : Word → JSlice) (t k : ℕ) (hg : GoodBelow D f (wk (List.replicate (t + 1) Digit.two) k).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) plus elong) κ := by
  induction k with
  | zero =>
    have e : wk (List.replicate (t + 1) Digit.two) 0 = List.replicate (t + 1) Digit.two := List.append_nil _
    rw [e] at hg ⊢
    exact h0 f t hg
  | succ k ih =>
    obtain ⟨κ, hκ⟩ := ih (fun u hu => hg u (by simp only [wk, List.length_append, List.length_replicate] at hu ⊢; omega))
    exact double_step D hS hA hsep f t k plus elong hg κ hκ

end FLatticePaper.Tiles.LStepDouble
