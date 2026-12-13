import FLatticePaper.Tiles.LStepTriple
import FLatticePaper.Tiles.OddBaseK0Short
import FLatticePaper.Tiles.OddBaseKOffsets
import FLatticePaper.Tiles.LPiecesAgreeAssembly

/-! # The plus odd L-correction at a triple base prefix

The decomposition at `3^(m+1) 2^k` has a chain of stems, one bridge and a chain of heads.
-/

namespace FLatticePaper.Tiles.OddBasePrefixPlus

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.SurgicalAlt (AltCoeff)
open FLatticePaper.Tiles.LStepTriple FLatticePaper.Tiles.LStepDouble
open FLatticePaper.Tiles.LTransport (mvx)

private theorem ocB_succ (k : ℕ) : ocB (k + 1) = ocB k + (oddKCoeff false true).1 := by
  unfold ocB
  rw [Nat.cast_succ, add_smul, one_smul]
  abel

private theorem ohc_ksucc (k i : ℕ) : ohc (k + 1) i = ohc k i + (oddKCoeff false true).1 := by
  unfold ohc
  rw [ocB_succ]
  abel

private theorem ostem_shift (R : PartialOdometer) (P : Word) (o a : Site) (j : ℕ) :
    ostemF R P o a (j + 1) = mvx (altOff P (oddKCoeff false true).1)
      (altAff P (oddKCoeff false true).1) (ostemF R P o a j) := by
  unfold ostemF
  rw [mvx_std]
  apply std_eq
  · rw [Nat.cast_succ, add_smul, one_smul, altOff_add]
    abel
  · rw [Nat.cast_succ, add_smul, one_smul, altAff_add]
    abel

private theorem ohead_shift (R H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site) (i : ℕ) :
    oheadF R H P (k + 1) o a i = mvx (altOff P (oddKCoeff false true).1)
      (altAff P (oddKCoeff false true).1) (oheadF R H P k o a i) := by
  refine piece_ext rfl ?_ ?_ ?_
  · show o + altOff P (ohc (k + 1) i) = o + altOff P (ohc k i) + _
    rw [ohc_ksucc, altOff_add]
    abel
  · show a + altAff P (ohc (k + 1) i) = a + altAff P (ohc k i) + _
    rw [ohc_ksucc, altAff_add]
    abel
  · show (if (true && i == 0) = true then _ else _) = {y | y - _ ∈ (if (true && i == 0) = true then _ else _)}
    by_cases hc : (true && i == 0) = true
    · rw [if_pos hc, if_pos hc]
      ext y
      simp only [Set.mem_setOf_eq, mem_img]
      have e1 : y - (o + altOff P (ohc (k + 1) 0)) =
          y - altOff P (oddKCoeff false true).1 - (o + altOff P (ohc k 0)) := by
        rw [ohc_ksucc, altOff_add]
        abel
      have e2 : y - (o + altOff P (((k + 1 : ℕ) : ℤ) • (oddKCoeff false true).1)) =
          y - altOff P (oddKCoeff false true).1 - (o + altOff P ((k : ℤ) • (oddKCoeff false true).1)) := by
        rw [Nat.cast_succ, add_smul, one_smul, altOff_add]
        abel
      rw [e1, e2]
    · rw [if_neg hc, if_neg hc]
      ext y
      simp

private theorem oshape_succ (R B H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site) (elong : Bool) :
    oshapeL R B H P (k + 1) o a elong =
      ostemF R P o a 0 :: ((oshapeL R B H P k o a elong).map
        (mvx (altOff P (oddKCoeff false true).1) (altAff P (oddKCoeff false true).1)) ++
        [oheadF R H P (k + 1) o a (nhf k elong), oheadF R H P (k + 1) o a (nhf k elong + 1)]) := by
  unfold oshapeL
  have hb : [stdPiece B (o + altOff P (ocB (k + 1)) + LCorrections.oddBridgeShift true false true)
        (a + altAff P (ocB (k + 1)))] =
      [stdPiece B (o + altOff P (ocB k) + LCorrections.oddBridgeShift true false true)
        (a + altAff P (ocB k))].map (mvx (altOff P (oddKCoeff false true).1) (altAff P (oddKCoeff false true).1)) := by
    simp only [List.map_cons, List.map_nil, mvx_std]
    congr 1
    apply std_eq
    · rw [ocB_succ, altOff_add]; abel
    · rw [ocB_succ, altAff_add]; abel
  simpa only [List.append_nil] using
    (shift_list (ostemF R P o a) (ostemF R P o a) (oheadF R H P k o a) (oheadF R H P (k + 1) o a)
      [stdPiece B (o + altOff P (ocB k) + LCorrections.oddBridgeShift true false true) (a + altAff P (ocB k))]
      [stdPiece B (o + altOff P (ocB (k + 1)) + LCorrections.oddBridgeShift true false true) (a + altAff P (ocB (k + 1)))]
      [] [] k (nhf k elong) (nhf (k + 1) elong) _ _ (ostem_shift R P o a) hb rfl
      (ohead_shift R H P k o a) (nhf_succ k elong))

private theorem oshape_first (R B H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site) (elong : Bool) :
    (oshapeL R B H P k o a elong)[0]? = some (ostemF R P o a 0) := by
  unfold oshapeL
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
    List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some]

private theorem oshape_last (R B H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site) (elong : Bool) :
    (oshapeL R B H P k o a elong)[(oshapeL R B H P k o a elong).length - 1]? =
      some (oheadF R H P k o a (nhf k elong - 1)) := by
  unfold oshapeL
  exact last_append_map _ _ _ (nhf_pos k elong)

private theorem oddPs_shape (D : JointData) (f : Word → JSlice) (m k : ℕ) (elong : Bool) :
    LStepAssembly.oddPs D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true elong =
      oshapeL (f (List.replicate m Digit.three)).tEven D.S.zeroO (f (List.replicate m Digit.three)).aEven
        (List.replicate (m + 1) Digit.three) k 0 0 elong := by
  obtain ⟨hk, hpre⟩ := LSidesOddV.wk2_trailing _ (TripleBaseProof.tb_trail (m + 1)) k
  have hlt : (List.replicate m Digit.three).length <
      (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k).length := by
    simp only [LSidesOddV.wk2, List.length_append, List.length_replicate]; omega
  show oddLPieces D.S _ _ _ _ _ true elong = _
  rw [oshape_eq D.S _ _ _ _ _ elong _ k hpre hk (w1_three m k) (trip m), init0,
    OddBaseKOffsets.oddLInitAff_three_two_plus]
  rw [SwapNonvac.regsAt_three_succ]
  simp only [SurgicalWeak.regOdo, JointRot.below_of_lt f _ _ hlt]
  rfl

private theorem ohc_isucc (k i : ℕ) : ohc k (i + 1) = ohc k i + (oddKCoeff false true).2.2.2 := by
  unfold ohc
  rw [Nat.cast_succ, add_smul ((i : ℤ) + 1) 1, one_smul]
  abel

private theorem ostem_pair (R : PartialOdometer) (P : Word) (o a : Site)
    (hc : ∃ c : ℤ, ∀ x, x ∈ R.dom → x + altOff P (oddKCoeff false true).1 ∈ R.dom →
      R.val (x + altOff P (oddKCoeff false true).1) - R.val x -
        dotS (altAff P (oddKCoeff false true).1) x = c) :
    ∃ c : ℤ, ∀ y ∈ (ostemF R P o a 0).placed, y ∈ (ostemF R P o a 1).placed →
      pieceVal (ostemF R P o a 0) y = pieceVal (ostemF R P o a 1) y + c := by
  obtain ⟨c, hc⟩ := hc
  have hoff : (ostemF R P o a 1).off = (ostemF R P o a 0).off + altOff P (oddKCoeff false true).1 := by
    simp [ostemF, stdPiece, altOff, SurgicalAlt.coeffOff]
  have haff : (ostemF R P o a 1).aff = (ostemF R P o a 0).aff + altAff P (oddKCoeff false true).1 := by
    simp [ostemF, stdPiece, altAff, SurgicalAlt.coeffAffine]
  exact ⟨_, fun y h1 h2 => pair_agree R _ _ _ _ c hc rfl rfl hoff haff y h1 h2⟩

private theorem ohead_pair (R H : PartialOdometer) (P : Word) (k : ℕ) (o a : Site)
    (hc : ∃ c : ℤ, ∀ x, x ∈ H.dom → x + altOff P (oddKCoeff false true).2.2.2 ∈ H.dom →
      H.val (x + altOff P (oddKCoeff false true).2.2.2) - H.val x -
        dotS (altAff P (oddKCoeff false true).2.2.2) x = c) (i : ℕ) :
    ∃ c : ℤ, ∀ y ∈ (oheadF R H P k o a (i + 1)).placed, y ∈ (oheadF R H P k o a i).placed →
      pieceVal (oheadF R H P k o a (i + 1)) y = pieceVal (oheadF R H P k o a i) y + c := by
  obtain ⟨c, hc⟩ := hc
  have hoff : (oheadF R H P k o a (i + 1)).off =
      (oheadF R H P k o a i).off + altOff P (oddKCoeff false true).2.2.2 := by
    show o + altOff P (ohc k (i + 1)) = o + altOff P (ohc k i) + _
    rw [ohc_isucc, altOff_add]
    abel
  have haff : (oheadF R H P k o a (i + 1)).aff =
      (oheadF R H P k o a i).aff + altAff P (oddKCoeff false true).2.2.2 := by
    show a + altAff P (ohc k (i + 1)) = a + altAff P (ohc k i) + _
    rw [ohc_isucc, altAff_add]
    abel
  refine ⟨-(c - dotS (altAff P (oddKCoeff false true).2.2.2) (oheadF R H P k o a (i + 1)).off), fun y h1 h2 => ?_⟩
  have h := pair_agree H _ _ _ _ c hc rfl rfl hoff haff y h2 h1
  linarith

private theorem step_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) (k + 1)).length)
    (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true true) κ) :
    ∃ κ' : ℕ → ℤ, PiecesAgree (LStepAssembly.oddPs D f
      (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true true) κ' := by
  have hcov : PiecesCovered (LStepAssembly.oddPs D f
      (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true true) :=
    JointGlue.oddLPieces_covered _ _ _ _ _ _ _ _
  obtain ⟨sep1, sep2, sep3⟩ := oddStepSep D hS hA f m k hg
  have hu : (List.replicate m Digit.three).length <
      (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) (k + 1)).length := by
    simp only [LSidesOddV.wk2, List.length_append, List.length_replicate]; omega
  have hp : (parentsAt (List.replicate (m + 1) Digit.three)).even = StandardClause.fracEven (List.replicate m Digit.three) :=
    (WeakStepAssembly.regsAt_parents _).2 _ (by rw [SwapNonvac.regsAt_three_succ])
  have htt : TileTranslation (f (List.replicate m Digit.three)).tEven
      (vQ1 (List.replicate (m + 1) Digit.three)) (vQ2 (List.replicate (m + 1) Digit.three))
      (aQ2 (List.replicate (m + 1) Digit.three)) := by
    simp only [vQ1, vQ2, aQ2, hp]; exact (hg _ hu).2.2.1.2.1
  have hal : LatticeSelfCompatible (f (List.replicate m Digit.three)).aEven
      (vQ1 (List.replicate (m + 1) Digit.three)) 0 := by
    simp only [vQ1, hp]; exact (hg _ hu).2.2.2.2.2.2.1
  have hScomp : ∃ c : ℤ, ∀ x, x ∈ (f (List.replicate m Digit.three)).tEven.dom →
      x + altOff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).1 ∈ (f (List.replicate m Digit.three)).tEven.dom →
      (f (List.replicate m Digit.three)).tEven.val (x + altOff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).1) -
        (f (List.replicate m Digit.three)).tEven.val x - dotS (altAff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).1) x = c := by
    convert LPiecesGeneric.compat_v2 _ _ _ _ htt using 1
    simp [altOff, altAff, SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine, oddKCoeff, aQ2, vQ2, offsetA]
  have hHcomp : ∃ c : ℤ, ∀ x, x ∈ (f (List.replicate m Digit.three)).aEven.dom →
      x + altOff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).2.2.2 ∈ (f (List.replicate m Digit.three)).aEven.dom →
      (f (List.replicate m Digit.three)).aEven.val (x + altOff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).2.2.2) -
        (f (List.replicate m Digit.three)).aEven.val x - dotS (altAff (List.replicate (m + 1) Digit.three) (oddKCoeff false true).2.2.2) x = c := by
    have hc := LPiecesGeneric.compat_of_lsc _ _ _ hal
    convert hc using 1
    simp [altOff, altAff, SurgicalAlt.coeffOff, SurgicalAlt.coeffAffine, oddKCoeff, vQ1]
    rfl
  rw [oddPs_shape] at hag hcov
  rw [oddPs_shape D f m (k + 1), oshape_succ] at sep1
  rw [oddPs_shape D f m k, oddPs_shape D f m (k + 1), oshape_succ] at sep2 sep3
  rw [oddPs_shape D f m (k + 1), oshape_succ]
  obtain ⟨n, hn⟩ : ∃ n, nhf k true = n + 1 := ⟨nhf k true - 1, by have := nhf_pos k true; omega⟩
  rw [hn] at sep1 sep2 sep3 ⊢
  have hpl := oshape_last (f (List.replicate m Digit.three)).tEven D.S.zeroO
    (f (List.replicate m Digit.three)).aEven (List.replicate (m + 1) Digit.three) k 0 0 true
  rw [hn, Nat.add_sub_cancel] at hpl
  obtain ⟨cS, hcS⟩ := ostem_pair _ _ 0 0 hScomp
  obtain ⟨c1, hc1⟩ := ohead_pair _ _ _ (k + 1) 0 0 hHcomp n
  obtain ⟨c2, hc2⟩ := ohead_pair _ _ _ (k + 1) 0 0 hHcomp (n + 1)
  refine LStepK.step_agree _ κ hag hcov _ _ _ _ _ _ _ (oshape_first _ _ _ _ _ _ _ _) hpl cS ?_ c1 ?_ c2 hc2 sep1 sep2 sep3
  · intro y hy h1 _
    rw [← ostem_shift] at h1 ⊢
    exact hcS y hy h1
  · intro y hy h1 _
    rw [← ohead_shift] at h1 ⊢
    exact hc1 y hy h1

private theorem elongated_eq_short_append (D : JointData) (f : Word → JSlice) (m k : ℕ) :
    LStepAssembly.oddPs D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true true =
      LStepAssembly.oddPs D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true false ++
        [oheadF (f (List.replicate m Digit.three)).tEven (f (List.replicate m Digit.three)).aEven
          (List.replicate (m + 1) Digit.three) k 0 0 (nhf k false)] := by
  rw [oddPs_shape, oddPs_shape]
  unfold oshapeL
  have hn : nhf k true = nhf k false + 1 := by
    change 2 * (k + 1) - 0 = 2 * (k + 1) - 1 + 1
    omega
  rw [hn, show List.range (nhf k false + 1) = List.range (nhf k false) ++ [nhf k false] from List.range_succ,
    List.map_append]
  simp only [List.map_cons, List.map_nil, List.append_assoc]

private theorem elongated_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.oddPs D f
      (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) k) true true) κ := by
  induction k with
  | zero =>
    refine ⟨OddBaseK0.kap0 ((m : ℤ) + 1), ?_⟩
    simpa [LSidesOddV.wk2] using
      OddBaseK0Unfold.oddPs_k0_agree D hS hA f m (by simpa [LSidesOddV.wk2] using hg)
  | succ k ih =>
    obtain ⟨κ, hκ⟩ := ih (fun u hu => hg u (by simp only [LSidesOddV.wk2, List.length_append, List.length_replicate] at hu ⊢; omega))
    exact step_agree D hS hA f m k hg κ hκ

/-- The plus odd L-correction pieces agree at every triple base prefix. -/
theorem odd_base_prefix_agree_plus (D : JointData) (elong : Bool) :
    LPiecesAgreeAssembly.OddBasePrefixAgree D true elong := by
  intro hS hA _ f m k hg
  cases elong with
  | true => exact elongated_agree D hS hA f m k hg
  | false =>
    cases k with
    | zero =>
      refine ⟨OddBaseK0.kap0 ((m : ℤ) + 1), ?_⟩
      simpa using OddBaseK0Short.oddPs_short_k0_agree D hS hA f m (by simpa using hg)
    | succ k =>
      obtain ⟨κ, hκ⟩ := elongated_agree D hS hA f m (k + 1) hg
      rw [elongated_eq_short_append] at hκ
      have h := OddBaseK0Short.piecesAgree_take _ κ
        (LStepAssembly.oddPs D f (LSidesOddV.wk2 (List.replicate (m + 1) Digit.three) (k + 1)) true false).length hκ
      exact ⟨κ, by simpa using h⟩

end FLatticePaper.Tiles.OddBasePrefixPlus
