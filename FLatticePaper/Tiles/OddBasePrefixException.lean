import FLatticePaper.Tiles.LStepTriple
import FLatticePaper.Tiles.OddBaseKOffsets
import FLatticePaper.Tiles.OddBasePrefixMinus

/-! # Values at the exceptional sites of an odd L-correction

The first alternate head of an odd correction has two exceptional sites, where it is one larger than the last stem.
-/

namespace FLatticePaper.Tiles.OddBasePrefixException

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.LStepTriple FLatticePaper.Tiles.LStepDouble FLatticePaper.Tiles.TripleValues

private theorem exceptional_values (P : ℤ) (hP : 1 ≤ P) (y : ℤ) (hy : y = 1 ∨ y = 2) :
    paperStairAltValue (2 * P + 1) (-2 * P, y - 2) - y + 1 =
      paperStairValue (2 * P + 1) (0, y) + 1 := by
  rcases hy with rfl | rfl <;> rw [pSV_eq] <;> unfold paperStairAltValue <;>
    simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq] <;> norm_num [min_def, max_def] <;> split_ifs <;> omega

private theorem clean_values (P : ℤ) (hP : 1 ≤ P) :
    paperStairAltValue (2 * P + 1) (1, 0) - 2 + 1 =
      paperStairValue (2 * P + 1) (2 * P + 1, 2) := by
  rw [pSV_eq]
  unfold paperStairAltValue
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  norm_num [min_def, max_def]
  split_ifs <;> omega

private theorem exceptional_minus_values (P y : ℤ) (hP : 1 ≤ P) (hy : y = 2 * P ∨ y = 2 * P + 1) :
    paperStairAltValue (2 * P + 1) (3, y + 1) + y = paperStairValue (2 * P + 1) (2, y) + 1 := by
  have hpoly : (y + 1) * (y + 1 + 1) = y * (y + 1) + 2 * (y + 1) := by ring
  have heven : y * (y + 1) % 2 = 0 := by
    rcases hy with h | h
    · rw [h]
      have hfact : (2 * P) * (2 * P + 1) = 2 * (P * (2 * P + 1)) := by ring
      rw [hfact]
      omega
    · rw [h]
      have hfact : (2 * P + 1) * (2 * P + 1 + 1) = 2 * ((2 * P + 1) * (P + 1)) := by ring
      rw [hfact]
      omega
  have hq : (y + 1) * (y + 1 + 1) / 2 = y * (y + 1) / 2 + y + 1 := by
    rw [hpoly]
    generalize y * (y + 1) = Q
    omega
  rw [pSV_eq]
  unfold paperStairAltValue
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  rw [hq]
  generalize y * (y + 1) / 2 = Q
  simp only [min_def, max_def]
  split_ifs <;> simp_all only [true_and] <;> omega

private theorem clean_minus_values (P : ℤ) (hP : 1 ≤ P) :
    paperStairAltValue (2 * P + 1) (2 - 2 * P, 2 * P + 1) + 2 * P =
      paperStairValue (2 * P + 1) (1 - 2 * P, 2 * P) := by
  have hq : (2 * P + 1) * (2 * P + 1 + 1) / 2 = (2 * P) * (2 * P + 1) / 2 + 2 * P + 1 := by
    have e : (2 * P + 1) * (2 * P + 1 + 1) = (2 * P) * (2 * P + 1) + 2 * (2 * P + 1) := by ring
    rw [e]
    generalize (2 * P) * (2 * P + 1) = Q
    omega
  rw [pSV_eq]
  unfold paperStairAltValue
  simp only [Set.indicator_apply, Set.mem_union, paperStairAltA, paperStairAltB, Set.mem_setOf_eq]
  rw [hq]
  generalize (2 * P) * (2 * P + 1) / 2 = Q
  simp only [min_def, max_def]
  split_ifs <;> omega

private theorem compare_pieces (P : ℤ) (hP : 1 ≤ P) (S H : Piece) (t a : Site)
    (hSd : ∀ x, x ∈ S.odo.dom ↔ x ∈ stairF (2 * P + 1))
    (hSv : ∀ x ∈ S.odo.dom, S.odo.val x = paperStairValue (2 * P + 1) x)
    (hHd : ∀ x, x ∈ H.odo.dom ↔ x ∈ paperStairAltTile (2 * P + 1))
    (hHv : ∀ x ∈ H.odo.dom, H.odo.val x = paperStairAltValue (2 * P + 1) x)
    (hSo : S.off = t) (hSa : S.aff = a) (hSe : S.exc = ∅)
    (hHo : H.off = t + (2 * P, 2)) (hHa : H.aff = a + (0, -1))
    (hHe : ∀ x, x ∈ H.exc ↔ x - (t + (2 * P, 2)) ∈ paperStairAltA (2 * P + 1) ∧
      x - t ∈ stairF (2 * P + 1))
    (cS cH : ℤ)
    (hag : ∀ x ∈ S.placed, x ∈ H.placed → x ∉ S.exc → x ∉ H.exc →
      pieceVal S x + cS = pieceVal H x + cH) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + cH = pieceVal S x + cS + 1 := by
  have hdiff (r : Site) : pieceVal H (t + r) - pieceVal S (t + r) =
      H.odo.val (r - (2 * P, 2)) - S.odo.val r - t.2 - r.2 := by
    have es : t + r - t = r := by abel
    have eh : t + r - (t + (2 * P, 2)) = r - (2 * P, 2) := by abel
    simp only [pieceVal, hSo, hSa, hHo, hHa, es, eh, dotS, Prod.fst_add, Prod.snd_add]
    ring
  have hzS : ((2 * P + 1, 2) : Site) ∈ S.odo.dom := by
    rw [hSd]
    simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hzH : ((1, 0) : Site) ∈ H.odo.dom := by
    rw [hHd]
    simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
      Set.mem_union, Set.mem_setOf_eq]
    omega
  let z : Site := t + (2 * P + 1, 2)
  have hzSp : z ∈ S.placed := by
    rw [OddBaseK0.mem_placed_iff, hSo]
    simpa [z] using hzS
  have hzHp : z ∈ H.placed := by
    rw [OddBaseK0.mem_placed_iff, hHo]
    have e : z - (t + (2 * P, 2)) = ((1, 0) : Site) := by
      simp [z]
    rwa [e]
  have hzHe : z ∉ H.exc := by
    rw [hHe]
    intro h
    have e : z - (t + (2 * P, 2)) = ((1, 0) : Site) := by
      simp [z]
    rw [e] at h
    simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq] at h
    omega
  have hκ := hag z hzSp hzHp (by rw [hSe]; exact Set.notMem_empty _) hzHe
  have hzDiff := hdiff (2 * P + 1, 2)
  have h1 : ((2 * P + 1, 2) : Site) - (2 * P, 2) = (1, 0) := by ext <;> simp
  rw [h1, hHv _ hzH, hSv _ hzS] at hzDiff
  have hclean := clean_values P hP
  have hc : cH - cS = 1 + t.2 := by
    change pieceVal S (t + (2 * P + 1, 2)) + cS = pieceVal H (t + (2 * P + 1, 2)) + cH at hκ
    dsimp only at hzDiff
    linarith
  intro x hx
  have hx' := (hHe x).1 hx
  have hxS : x ∈ S.placed := by
    rw [OddBaseK0.mem_placed_iff, hSo, hSd]
    exact hx'.2
  have hxH : x ∈ H.placed := by
    rw [OddBaseK0.mem_placed_iff, hHo, hHd]
    exact Or.inl (Or.inl (Or.inl hx'.1))
  let r := x - t
  have hrS : r ∈ stairF (2 * P + 1) := hx'.2
  have hrA : r - (2 * P, 2) ∈ paperStairAltA (2 * P + 1) := by
    have e : r - (2 * P, 2) = x - (t + (2 * P, 2)) := by dsimp [r]; abel
    rw [e]
    exact hx'.1
  have hrcoords : r.1 = 0 ∧ (r.2 = 1 ∨ r.2 = 2) := by
    simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq, Prod.fst_sub, Prod.snd_sub] at hrA
    simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrS
    omega
  have hrS' : r ∈ S.odo.dom := (hSd r).2 hx'.2
  have hrH' : r - (2 * P, 2) ∈ H.odo.dom := (hHd _).2 (Or.inl (Or.inl (Or.inl hrA)))
  have hraw := hdiff r
  rw [hHv _ hrH', hSv _ hrS'] at hraw
  have hv := exceptional_values P hP r.2 hrcoords.2
  have hr : r = (0, r.2) := by ext <;> simp [hrcoords.1]
  rw [hr] at hraw
  dsimp only at hraw
  have hr' : t + (0, r.2) = x := by rw [← hr]; dsimp [r]; abel
  rw [hr'] at hraw
  simp only [Prod.mk_sub_mk, zero_sub] at hraw
  have en : -(2 * P) = -2 * P := by ring
  rw [en] at hraw
  refine ⟨hxS, hxH, ?_⟩
  linarith

private theorem compare_minus_pieces (P : ℤ) (hP : 1 ≤ P) (S H : Piece) (t a : Site)
    (hSd : ∀ x, x ∈ S.odo.dom ↔ x ∈ stairF (2 * P + 1))
    (hSv : ∀ x ∈ S.odo.dom, S.odo.val x = paperStairValue (2 * P + 1) x)
    (hHd : ∀ x, x ∈ H.odo.dom ↔ x ∈ paperStairAltTile (2 * P + 1))
    (hHv : ∀ x ∈ H.odo.dom, H.odo.val x = paperStairAltValue (2 * P + 1) x)
    (hSo : S.off = t) (hSa : S.aff = a) (hSe : S.exc = ∅)
    (hHo : H.off = t + (-1, -1)) (hHa : H.aff = a + (0, 1))
    (hHe : ∀ x, x ∈ H.exc ↔ x - (t + (-1, -1)) ∈ paperStairAltA (2 * P + 1) ∧
      x - t ∈ stairF (2 * P + 1))
    (cS cH : ℤ)
    (hag : ∀ x ∈ S.placed, x ∈ H.placed → x ∉ S.exc → x ∉ H.exc →
      pieceVal S x + cS = pieceVal H x + cH) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + cH = pieceVal S x + cS + 1 := by
  have hdiff (r : Site) : pieceVal H (t + r) - pieceVal S (t + r) =
      H.odo.val (r + (1, 1)) - S.odo.val r + t.2 + r.2 := by
    have es : t + r - t = r := by abel
    have eh : t + r - (t + (-1, -1)) = r + (1, 1) := by ext <;> simp
    simp only [pieceVal, hSo, hSa, hHo, hHa, es, eh, dotS, Prod.fst_add, Prod.snd_add]
    ring
  have hzS : ((1 - 2 * P, 2 * P) : Site) ∈ S.odo.dom := by
    rw [hSd]
    simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hzH : ((2 - 2 * P, 2 * P + 1) : Site) ∈ H.odo.dom := by
    rw [hHd]
    simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
      Set.mem_union, Set.mem_setOf_eq]
    omega
  let z : Site := t + (1 - 2 * P, 2 * P)
  have hzSp : z ∈ S.placed := by
    rw [OddBaseK0.mem_placed_iff, hSo]
    simpa [z] using hzS
  have hzHp : z ∈ H.placed := by
    rw [OddBaseK0.mem_placed_iff, hHo]
    have e : z - (t + (-1, -1)) = ((2 - 2 * P, 2 * P + 1) : Site) := by
      dsimp [z]
      ext <;> simp
      ring
    rwa [e]
  have hzHe : z ∉ H.exc := by
    rw [hHe]
    intro h
    have e : z - (t + (-1, -1)) = ((2 - 2 * P, 2 * P + 1) : Site) := by
      dsimp [z]
      ext <;> simp
      ring
    rw [e] at h
    simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq] at h
    omega
  have hκ := hag z hzSp hzHp (by rw [hSe]; exact Set.notMem_empty _) hzHe
  have hzDiff := hdiff (1 - 2 * P, 2 * P)
  have h1 : ((1 - 2 * P, 2 * P) : Site) + (1, 1) = (2 - 2 * P, 2 * P + 1) := by
    ext <;> simp
    ring
  rw [h1, hHv _ hzH, hSv _ hzS] at hzDiff
  have hclean := clean_minus_values P hP
  have hc : cH - cS = -t.2 := by
    change pieceVal S (t + (1 - 2 * P, 2 * P)) + cS = pieceVal H (t + (1 - 2 * P, 2 * P)) + cH at hκ
    dsimp only at hzDiff
    linarith
  intro x hx
  have hx' := (hHe x).1 hx
  have hxS : x ∈ S.placed := by
    rw [OddBaseK0.mem_placed_iff, hSo, hSd]
    exact hx'.2
  have hxH : x ∈ H.placed := by
    rw [OddBaseK0.mem_placed_iff, hHo, hHd]
    exact Or.inl (Or.inl (Or.inl hx'.1))
  let r := x - t
  have hrS : r ∈ stairF (2 * P + 1) := hx'.2
  have hrA : r + (1, 1) ∈ paperStairAltA (2 * P + 1) := by
    have e : r + (1, 1) = x - (t + (-1, -1)) := by dsimp [r]; ext <;> simp <;> ring
    rw [e]
    exact hx'.1
  have hrcoords : r.1 = 2 ∧ (r.2 = 2 * P ∨ r.2 = 2 * P + 1) := by
    simp only [paperStairAltA, Set.mem_union, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at hrA
    simp only [stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrS
    omega
  have hrS' : r ∈ S.odo.dom := (hSd r).2 hx'.2
  have hrH' : r + (1, 1) ∈ H.odo.dom := (hHd _).2 (Or.inl (Or.inl (Or.inl hrA)))
  have hraw := hdiff r
  rw [hHv _ hrH', hSv _ hrS'] at hraw
  have hv := exceptional_minus_values P r.2 hP hrcoords.2
  have hr : r = (2, r.2) := by ext <;> simp [hrcoords.1]
  rw [hr] at hraw
  dsimp only at hraw
  have hr' : t + (2, r.2) = x := by rw [← hr]; dsimp [r]; abel
  rw [hr'] at hraw
  simp only [Prod.mk_add_mk] at hraw
  norm_num at hraw
  refine ⟨hxS, hxH, ?_⟩
  linarith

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

private theorem get_stem (R B H : PartialOdometer) (P : Word) (k : ℕ) (elong : Bool) :
    (oshapeL R B H P k 0 0 elong)[k]? = some (ostemF R P 0 0 k) := by
  unfold oshapeL
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
    List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some]

private theorem get_head (R B H : PartialOdometer) (P : Word) (k : ℕ) (elong : Bool) :
    (oshapeL R B H P k 0 0 elong)[k + 2]? = some (oheadF R H P k 0 0 0) := by
  unfold oshapeL
  have hi : ((List.range (k + 1)).map (ostemF R P 0 0) ++
      [stdPiece B (0 + altOff P (ocB k) + LCorrections.oddBridgeShift true false true)
        (0 + altAff P (ocB k))]).length ≤ k + 2 := by simp
  rw [List.getElem?_append_right hi]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  rw [show k + 2 - (k + 1 + 1) = 0 by omega, List.getElem?_map,
    List.getElem?_range (by have := nhf_pos k elong; omega), Option.map_some]

/-- At the exceptional sites of the first head, its value is one above the last stem for either length. -/
theorem odd_plus_exception_values_all (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ) (elong : Bool)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true elong) κ)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true elong)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true elong)[k + 2]? = some H) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + κ (k + 2) = pieceVal S x + κ k + 1 := by
  let P := List.replicate (m + 1) Digit.three
  let R := (f (List.replicate m Digit.three)).tEven
  let A := (f (List.replicate m Digit.three)).aEven
  have hs' : (LStepAssembly.oddPs D f (LSidesOddV.wk2 P k) true elong)[k]? =
      some (ostemF R P 0 0 k) := by rw [oddPs_shape]; exact get_stem _ _ _ _ _ _
  have hh' : (LStepAssembly.oddPs D f (LSidesOddV.wk2 P k) true elong)[k + 2]? =
      some (oheadF R A P k 0 0 0) := by rw [oddPs_shape]; exact get_head _ _ _ _ _ _
  have es : S = ostemF R P 0 0 k := Option.some.inj (hs.symm.trans hs')
  have eh : H = oheadF R A P k 0 0 0 := Option.some.inj (hh.symm.trans hh')
  have hu : (List.replicate m Digit.three).length <
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length := by simp; omega
  have hb : Standard.IsBase (List.replicate m Digit.three) :=
    Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f _ hg _ hu hb
  obtain ⟨hRd, hRv⟩ := TripleBaseProof.tb_even_full m _ _ hPB
  obtain ⟨hAd, hAv⟩ := AltSevenFamilyB.baseAEven_three D hA f _ hg m hu
  let t : Site := (-(2 * (m : ℤ) + 2) * (k : ℤ), (2 * (m : ℤ) + 4) * (k : ℤ))
  let a : Site := altAff P ((k : ℤ) • (oddKCoeff false true).1)
  have ed : (2 : ℤ) * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
  have ho : altOff P (ohc k 0) = t + (2 * ((m : ℤ) + 1), 2) := by
    dsimp [P, t]
    rw [headOff]
    ext <;> simp <;> ring
  have ht : altOff P ((k : ℤ) • (oddKCoeff false true).1) = t := by
    simpa [P, t] using stemOff m k
  have ha : altAff P (ohc k 0) = a + (0, -1) := by
    dsimp [a, P, altAff, SurgicalAlt.coeffAffine, ohc, ocB, oddKCoeff]
    simp [TripleBaseProof.tb_par]
  have eP : (2 : ℤ) * (P.length : ℤ) + 1 = 2 * (m : ℤ) + 3 := by
    simp [P]
    ring
  have hex : ∀ x, x ∈ (oheadF R A P k 0 0 0).exc ↔
      x - (t + (2 * ((m : ℤ) + 1), 2)) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
        x - t ∈ stairF (2 * ((m : ℤ) + 1) + 1) := by
    intro x
    simp only [oheadF, Bool.true_and, beq_self_eq_true, if_true, Set.mem_setOf_eq, zero_add,
      LStepDouble.mem_img, ho, ht, ed, eP, R, hRd]
  have hz : ∀ x : Site, x + ((0 : ℤ), (0 : ℤ)) = x := fun x => by simp
  have hcompat : ∀ x ∈ S.placed, x ∈ H.placed → x ∉ S.exc → x ∉ H.exc →
      pieceVal S x + κ k = pieceVal H x + κ (k + 2) :=
    fun x h1 h2 h3 h4 => hag k (k + 2) S H hs hh x h1 h2 h3 h4
  apply compare_pieces ((m : ℤ) + 1) (by omega) S H t a
  · intro x; rw [es]; simpa [ostemF, stdPiece, R, ed] using congrArg (fun T : Finset Site => x ∈ T) hRd
  · intro x hx; rw [es] at hx ⊢; simpa [ostemF, stdPiece, R, ed] using hRv x hx
  · intro x; rw [eh]; simpa [oheadF, A, ed, hz] using hAd x
  · intro x hx; rw [eh] at hx ⊢; simpa [oheadF, A, ed, hz] using hAv x hx
  · rw [es]; simpa [ostemF, stdPiece] using ht
  · rw [es]; simp [ostemF, stdPiece, a]
  · rw [es]; rfl
  · rw [eh]; simpa [oheadF] using ho
  · rw [eh]; simpa [oheadF] using ha
  · intro x; rw [eh]; exact hex x
  · exact hcompat

/-- At the exceptional sites of the first head, its value is one above the last stem. -/
theorem odd_plus_exception_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true true) κ)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true true)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) true true)[k + 2]? = some H) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + κ (k + 2) = pieceVal S x + κ k + 1 := by
  exact odd_plus_exception_values_all D hS hA f m k true hg κ hag S H hs hh

/-- At the exceptional sites of the first negative head, it is one above the last stem. -/
theorem odd_minus_exception_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ) (elong : Bool)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) false elong) κ)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) false elong)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) false elong)[k + 2]? = some H) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + κ (k + 2) = pieceVal S x + κ k + 1 := by
  let P := List.replicate (m + 1) Digit.three
  let u := LSidesOddV.wk2 P k
  let R := (f (List.replicate m Digit.three)).tEven
  let A := (f (List.replicate m Digit.three)).aEven
  obtain ⟨ht, hp⟩ := LSidesOddV.wk2_trailing P (TripleBaseProof.tb_trail (m + 1)) k
  have ht' : trailingCount Digit.two u = k := ht
  have hp' : stripTrailing Digit.two u = P := hp
  have hW : W1Odd u = false := w1_three m k
  have htr : (!(stripTrailing Digit.two u).isEmpty &&
      (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true := by
    change (!(stripTrailing Digit.two (LSidesOddV.wk2 P k)).isEmpty && _) = true
    rw [hp]
    exact trip m
  have hu : (List.replicate m Digit.three).length < u.length := by
    simp only [u, P, LSidesOddV.wk2, List.length_append, List.length_replicate]; omega
  have hb : below f u (List.replicate m Digit.three) = f (List.replicate m Digit.three) :=
    JointRot.below_of_lt f u _ hu
  have hr : (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 = some (List.replicate m Digit.three) := by
    change (SurgicalWeak.regsAt (stripTrailing Digit.two (LSidesOddV.wk2 P k))).2 = _
    rw [hp, SwapNonvac.regsAt_three_succ]
  have hrP : (SurgicalWeak.regsAt P).2 = some (List.replicate m Digit.three) := by
    simpa only [hp'] using hr
  have hg' : JointInduction.GoodBelow D f u.length := hg
  have hbbase : Standard.IsBase (List.replicate m Digit.three) :=
    Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
  have hPB := SwapBaseTiles.base_tiles_paper D hS f _ hg' _ hu hbbase
  obtain ⟨hRd, hRv⟩ := TripleBaseProof.tb_even_full m _ _ hPB
  obtain ⟨hAd, hAv⟩ := AltSevenFamilyB.baseAEven_three D hA f _ hg' m hu
  let t := ConnectedAltL.oStemPos u false k
  let a := TileHalfTurnL.oAffAt u false (TileHalfTurnL.oStemC u false k)
  have hstems := (LSidesOddTriple.oddL_entriesT D.S (fun v => (below f u v).tOdd)
    (fun v => (below f u v).tEven) (fun v => (below f u v).aOdd)
    (fun v => (below f u v).aEven) u false elong htr).1
  have hsent := hstems k (by change k ≤ trailingCount Digit.two (LSidesOddV.wk2 P k); rw [ht])
  have hs0 : (LStepAssembly.oddPs D f u false elong)[k]? = some (stdPiece R t a) := by
    simpa only [LStepAssembly.oddPs, hr, SurgicalWeak.regOdo, hb, R, t, a] using hsent
  have es : S = stdPiece R t a := Option.some.inj (hs.symm.trans hs0)
  have hi : 0 < 2 * (trailingCount Digit.two u + 1) - (if elong then 0 else 1) := by
    change 0 < 2 * (trailingCount Digit.two (LSidesOddV.wk2 P k) + 1) - _
    rw [ht]
    cases elong <;> simp
    omega
  obtain ⟨E, hHead, hE⟩ := OddBasePrefixMinus.oddL_head_exception D.S
    (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven)
    (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u false elong 0 htr hi
  let hpos := ConnectedAltL.oHeadPos u false 0
  let haff := TileHalfTurnL.oAffAt u false (TileHalfTurnL.oHeadC u false 0)
  have hh0 : (LStepAssembly.oddPs D f u false elong)[k + 2]? = some (⟨A, hpos, haff, E⟩ : Piece) := by
    simpa only [LStepAssembly.oddPs, ht', hr, SurgicalWeak.regOdo, hb, A, hpos, haff, Nat.add_zero,
      show k + 1 + 1 = k + 2 by omega] using hHead
  have eh : H = (⟨A, hpos, haff, E⟩ : Piece) := Option.some.inj (hh.symm.trans hh0)
  have ho : hpos = t + (-1, -1) := by
    dsimp [hpos, t, ConnectedAltL.oHeadPos, ConnectedAltL.oStemPos]
    rw [show stripTrailing Digit.two u = P from hp, show trailingCount Digit.two u = k from ht, hW]
    simp [oddKCoeff, altOff, SurgicalAlt.coeffOff, P, vP1, vP2, vQ1, vQ2, TripleBaseProof.tb_par,
      texV1Odd, texV1Even, texV2]
    ext <;> simp <;> ring
  have ha : haff = a + (0, 1) := by
    dsimp [haff, a, TileHalfTurnL.oAffAt, TileHalfTurnL.oHeadC, TileHalfTurnL.oStemC]
    rw [show stripTrailing Digit.two u = P from hp, show trailingCount Digit.two u = k from ht, hW]
    simp [oddKCoeff, altAff, SurgicalAlt.coeffAffine, P, TripleBaseProof.tb_par]
    ext <;> simp
    ring
  have ed : (2 : ℤ) * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
  have eP : (2 : ℤ) * (P.length : ℤ) + 1 = 2 * (m : ℤ) + 3 := by
    simp [P]
    ring
  have hex : ∀ x, x ∈ H.exc ↔ x - (t + (-1, -1)) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
      x - t ∈ stairF (2 * ((m : ℤ) + 1) + 1) := by
    intro x
    rw [eh]
    simpa only [true_and, hp', ht', hrP, SurgicalWeak.regOdo, hb, R, hRd, hpos, t, ho, eP, ed] using hE x
  have hz : ∀ x : Site, x + ((0 : ℤ), (0 : ℤ)) = x := fun x => by simp
  have hcompat : ∀ x ∈ S.placed, x ∈ H.placed → x ∉ S.exc → x ∉ H.exc →
      pieceVal S x + κ k = pieceVal H x + κ (k + 2) :=
    fun x h1 h2 h3 h4 => hag k (k + 2) S H hs hh x h1 h2 h3 h4
  apply compare_minus_pieces ((m : ℤ) + 1) (by omega) S H t a
  · intro x; rw [es]; simpa [stdPiece, R, ed] using congrArg (fun T : Finset Site => x ∈ T) hRd
  · intro x hx; rw [es] at hx ⊢; simpa [stdPiece, R, ed] using hRv x hx
  · intro x; rw [eh]; simpa [A, ed, hz] using hAd x
  · intro x hx; rw [eh] at hx ⊢; simpa [A, ed, hz] using hAv x hx
  · rw [es]; rfl
  · rw [es]; rfl
  · rw [es]; rfl
  · rw [eh]; exact ho
  · rw [eh]; exact ha
  · exact hex
  · exact hcompat

/-- The first odd L-correction head is one above the last stem at its exceptional sites. -/
theorem odd_first_head_exception_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ) (plus elong : Bool)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (κ : ℕ → ℤ)
    (hag : PiecesAgree (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong) κ)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k + 2]? = some H) :
    ∀ x ∈ H.exc, x ∈ S.placed ∧ x ∈ H.placed ∧ pieceVal H x + κ (k + 2) = pieceVal S x + κ k + 1 := by
  cases plus with
  | false => exact odd_minus_exception_values D hS hA f m k elong hg κ hag S H hs hh
  | true => exact odd_plus_exception_values_all D hS hA f m k elong hg κ hag S H hs hh

private theorem plus_exception_set (P : ℤ) (hP : 1 ≤ P) (t : Site) (E : Set Site)
    (hex : ∀ x, x ∈ E ↔ x - (t + (2 * P, 2)) ∈ paperStairAltA (2 * P + 1) ∧
      x - t ∈ stairF (2 * P + 1)) :
    E = {t + (0, 1), t + (0, 2)} := by
  ext x
  rw [hex]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, paperStairAltA, Set.mem_union,
    Set.mem_setOf_eq, stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

private theorem minus_exception_set (P : ℤ) (hP : 1 ≤ P) (t : Site) (E : Set Site)
    (hex : ∀ x, x ∈ E ↔ x - (t + (-1, -1)) ∈ paperStairAltA (2 * P + 1) ∧
      x - t ∈ stairF (2 * P + 1)) :
    E = {t + (2, 2 * P), t + (2, 2 * P + 1)} := by
  ext x
  rw [hex]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, paperStairAltA, Set.mem_union,
    Set.mem_setOf_eq, stairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The first odd head has exactly the two exceptional sites in the last stem's frame. -/
theorem odd_first_head_exception_set (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (_hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ) (plus elong : Bool)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k + 2]? = some H) :
    H.exc = if plus then {S.off + (0, 1), S.off + (0, 2)}
      else {S.off + (2, 2 * ((m : ℤ) + 1)), S.off + (2, 2 * ((m : ℤ) + 1) + 1)} := by
  cases plus with
  | true =>
    let P := List.replicate (m + 1) Digit.three
    let R := (f (List.replicate m Digit.three)).tEven
    let A := (f (List.replicate m Digit.three)).aEven
    have hs' : (LStepAssembly.oddPs D f (LSidesOddV.wk2 P k) true elong)[k]? =
        some (ostemF R P 0 0 k) := by rw [oddPs_shape]; exact get_stem _ _ _ _ _ _
    have hh' : (LStepAssembly.oddPs D f (LSidesOddV.wk2 P k) true elong)[k + 2]? =
        some (oheadF R A P k 0 0 0) := by rw [oddPs_shape]; exact get_head _ _ _ _ _ _
    have es : S = ostemF R P 0 0 k := Option.some.inj (hs.symm.trans hs')
    have eh : H = oheadF R A P k 0 0 0 := Option.some.inj (hh.symm.trans hh')
    have hu : (List.replicate m Digit.three).length <
        (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length := by simp; omega
    have hb : Standard.IsBase (List.replicate m Digit.three) :=
      Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
    have hPB := SwapBaseTiles.base_tiles_paper D hS f _ hg _ hu hb
    have hRd := (TripleBaseProof.tb_even_full m _ _ hPB).1
    let t : Site := (-(2 * (m : ℤ) + 2) * (k : ℤ), (2 * (m : ℤ) + 4) * (k : ℤ))
    have ed : (2 : ℤ) * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
    have ho : altOff P (ohc k 0) = t + (2 * ((m : ℤ) + 1), 2) := by
      dsimp [P, t]
      rw [headOff]
      ext <;> simp <;> ring
    have ht : altOff P ((k : ℤ) • (oddKCoeff false true).1) = t := by
      simpa [P, t] using stemOff m k
    have eP : (2 : ℤ) * (P.length : ℤ) + 1 = 2 * (m : ℤ) + 3 := by
      simp [P]
      ring
    have hex : ∀ x, x ∈ H.exc ↔
        x - (t + (2 * ((m : ℤ) + 1), 2)) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
          x - t ∈ stairF (2 * ((m : ℤ) + 1) + 1) := by
      intro x
      rw [eh]
      simp only [oheadF, Bool.true_and, beq_self_eq_true, if_true, Set.mem_setOf_eq, zero_add,
        LStepDouble.mem_img, ho, ht, ed, eP, R, hRd]
    have hso : S.off = t := by
      rw [es]
      simpa [ostemF, stdPiece] using ht
    change H.exc = {S.off + (0, 1), S.off + (0, 2)}
    rw [hso]
    exact plus_exception_set ((m : ℤ) + 1) (by omega) t H.exc hex
  | false =>
    let P := List.replicate (m + 1) Digit.three
    let u := LSidesOddV.wk2 P k
    let R := (f (List.replicate m Digit.three)).tEven
    let A := (f (List.replicate m Digit.three)).aEven
    obtain ⟨ht, hp⟩ := LSidesOddV.wk2_trailing P (TripleBaseProof.tb_trail (m + 1)) k
    have ht' : trailingCount Digit.two u = k := ht
    have hp' : stripTrailing Digit.two u = P := hp
    have hW : W1Odd u = false := w1_three m k
    have htr : (!(stripTrailing Digit.two u).isEmpty &&
        (stripTrailing Digit.two u).all (fun d => decide (d = Digit.three))) = true := by
      change (!(stripTrailing Digit.two (LSidesOddV.wk2 P k)).isEmpty && _) = true
      rw [hp]
      exact trip m
    have hu : (List.replicate m Digit.three).length < u.length := by
      simp only [u, P, LSidesOddV.wk2, List.length_append, List.length_replicate]; omega
    have hb : below f u (List.replicate m Digit.three) = f (List.replicate m Digit.three) :=
      JointRot.below_of_lt f u _ hu
    have hr : (SurgicalWeak.regsAt (stripTrailing Digit.two u)).2 = some (List.replicate m Digit.three) := by
      change (SurgicalWeak.regsAt (stripTrailing Digit.two (LSidesOddV.wk2 P k))).2 = _
      rw [hp, SwapNonvac.regsAt_three_succ]
    have hrP : (SurgicalWeak.regsAt P).2 = some (List.replicate m Digit.three) := by
      simpa only [hp'] using hr
    have hg' : JointInduction.GoodBelow D f u.length := hg
    have hbbase : Standard.IsBase (List.replicate m Digit.three) :=
      Or.inr (Or.inl fun d hd => List.eq_of_mem_replicate hd)
    have hPB := SwapBaseTiles.base_tiles_paper D hS f _ hg' _ hu hbbase
    have hRd := (TripleBaseProof.tb_even_full m _ _ hPB).1
    let t := ConnectedAltL.oStemPos u false k
    let a := TileHalfTurnL.oAffAt u false (TileHalfTurnL.oStemC u false k)
    have hstems := (LSidesOddTriple.oddL_entriesT D.S (fun v => (below f u v).tOdd)
      (fun v => (below f u v).tEven) (fun v => (below f u v).aOdd)
      (fun v => (below f u v).aEven) u false elong htr).1
    have hsent := hstems k (by change k ≤ trailingCount Digit.two (LSidesOddV.wk2 P k); rw [ht])
    have hs0 : (LStepAssembly.oddPs D f u false elong)[k]? = some (stdPiece R t a) := by
      simpa only [LStepAssembly.oddPs, hr, SurgicalWeak.regOdo, hb, R, t, a] using hsent
    have es : S = stdPiece R t a := Option.some.inj (hs.symm.trans hs0)
    have hi : 0 < 2 * (trailingCount Digit.two u + 1) - (if elong then 0 else 1) := by
      change 0 < 2 * (trailingCount Digit.two (LSidesOddV.wk2 P k) + 1) - _
      rw [ht]
      cases elong <;> simp
      omega
    obtain ⟨E, hHead, hE⟩ := OddBasePrefixMinus.oddL_head_exception D.S
      (fun v => (below f u v).tOdd) (fun v => (below f u v).tEven)
      (fun v => (below f u v).aOdd) (fun v => (below f u v).aEven) u false elong 0 htr hi
    let hpos := ConnectedAltL.oHeadPos u false 0
    let haff := TileHalfTurnL.oAffAt u false (TileHalfTurnL.oHeadC u false 0)
    have hh0 : (LStepAssembly.oddPs D f u false elong)[k + 2]? = some (⟨A, hpos, haff, E⟩ : Piece) := by
      simpa only [LStepAssembly.oddPs, ht', hr, SurgicalWeak.regOdo, hb, A, hpos, haff, Nat.add_zero,
        show k + 1 + 1 = k + 2 by omega] using hHead
    have eh : H = (⟨A, hpos, haff, E⟩ : Piece) := Option.some.inj (hh.symm.trans hh0)
    have ho : hpos = t + (-1, -1) := by
      dsimp [hpos, t, ConnectedAltL.oHeadPos, ConnectedAltL.oStemPos]
      rw [show stripTrailing Digit.two u = P from hp, show trailingCount Digit.two u = k from ht, hW]
      simp [oddKCoeff, altOff, SurgicalAlt.coeffOff, P, vP1, vP2, vQ1, vQ2, TripleBaseProof.tb_par,
        texV1Odd, texV1Even, texV2]
      ext <;> simp <;> ring
    have ed : (2 : ℤ) * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
    have eP : (2 : ℤ) * (P.length : ℤ) + 1 = 2 * (m : ℤ) + 3 := by
      simp [P]
      ring
    have hex : ∀ x, x ∈ H.exc ↔ x - (t + (-1, -1)) ∈ paperStairAltA (2 * ((m : ℤ) + 1) + 1) ∧
        x - t ∈ stairF (2 * ((m : ℤ) + 1) + 1) := by
      intro x
      rw [eh]
      simpa only [true_and, hp', ht', hrP, SurgicalWeak.regOdo, hb, R, hRd, hpos, t, ho, eP, ed] using hE x
    have hso : S.off = t := by rw [es]; rfl
    change H.exc = {S.off + (2, 2 * ((m : ℤ) + 1)), S.off + (2, 2 * ((m : ℤ) + 1) + 1)}
    rw [hso]
    exact minus_exception_set ((m : ℤ) + 1) (by omega) t H.exc hex

/-- The first odd head has two distinct exceptional sites. -/
theorem odd_first_head_exception_count (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (m k : ℕ) (plus elong : Bool)
    (hg : JointInduction.GoodBelow D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two).length)
    (S H : Piece)
    (hs : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k]? = some S)
    (hh : (LStepAssembly.oddPs D f
      (List.replicate (m + 1) Digit.three ++ List.replicate k Digit.two) plus elong)[k + 2]? = some H) :
    ∃ a b : Site, a ≠ b ∧ H.exc = {a, b} := by
  have hset := odd_first_head_exception_set D hS hA f m k plus elong hg S H hs hh
  cases plus with
  | true =>
    change H.exc = {S.off + (0, 1), S.off + (0, 2)} at hset
    refine ⟨S.off + (0, 1), S.off + (0, 2), ?_, hset⟩
    intro h
    have h' := congrArg Prod.snd h
    simp only [Prod.snd_add] at h'
    omega
  | false =>
    change H.exc = {S.off + (2, 2 * ((m : ℤ) + 1)), S.off + (2, 2 * ((m : ℤ) + 1) + 1)} at hset
    refine ⟨S.off + (2, 2 * ((m : ℤ) + 1)), S.off + (2, 2 * ((m : ℤ) + 1) + 1), ?_, hset⟩
    intro h
    have h' := congrArg Prod.snd h
    simp only [Prod.snd_add] at h'
    omega

end FLatticePaper.Tiles.OddBasePrefixException
