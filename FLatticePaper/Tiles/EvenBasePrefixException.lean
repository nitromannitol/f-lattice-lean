import FLatticePaper.Tiles.EvenBaseK0Unfold
import FLatticePaper.Tiles.LStepBaseMinus
import FLatticePaper.Tiles.OddLevelTransport

/-! # Values at the exceptional sites of the even base-prefix L-corrections

The first alternate head has two exceptional sites in the last stem at each prefix `2^(n+1) 3^k`.
Their value comparison is determined by an untrimmed point common to both pieces. -/

namespace FLatticePaper.Tiles.EvenBasePrefixException

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointGlue SurgicalWeak JointInduction
open Standard EvenPlusPairs LStepDouble LTransport
open LSidesEvenK (wk)

private theorem plus_excess (n x y : ℤ) (hn : 0 ≤ n)
    (hS : (x - 1, y) ∈ nstairF (2 * n + 3))
    (hA : (x, y - 1) ∈ paperNearStairAltA (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x, y - 1) + (x - y) =
      paperNearStairValue (2 * n + 3) (x - 1, y) + 1 := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq] at hA
  have hx : 2 * n + 3 ≤ x ∧ x ≤ 2 * n + 4 := by omega
  have hy : y = 2 * n + 2 := by omega
  rw [nsv_eq, nsav_eq]
  have hquad := quad_SH0 (y - x)
  rw [show y - x + 1 = y - (x - 1) by ring,
    show y - x - 1 = y - 1 - x by ring] at hquad
  rw [if_pos (Or.inr (Or.inl (hA.resolve_left (by omega))))]
  rw [if_neg (by omega), min_eq_right (by omega), min_eq_right (by omega),
    min_eq_right (by omega), max_eq_right (by omega)]
  linarith

private theorem minus_excess (n x y : ℤ) (hn : 0 ≤ n)
    (hS : (x + 1, y - 2 * n - 4) ∈ nstairF (2 * n + 3))
    (hA : (x - 1, y - 2) ∈ paperNearStairAltA (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x - 1, y - 2) + (x - y) - (n ^ 2 + 5 * n + 7) =
      paperNearStairValue (2 * n + 3) (x + 1, y - 2 * n - 4) + ((n + 2) * x - (n + 3) * y) + 1 := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq] at hA
  have hx : 0 ≤ x ∧ x ≤ 1 := by omega
  have hy : y = 4 * n + 8 := by omega
  rw [nsv_eq, nsav_eq]
  have hquad := quad_H0H1 n (y - x)
  rw [show y - x - 2 * n - 5 = y - 2 * n - 4 - (x + 1) by ring,
    show y - x - 1 = y - 2 - (x - 1) by ring] at hquad
  rw [if_pos (Or.inl (hA.resolve_right (by omega)))]
  rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega),
    min_eq_left (by omega), max_eq_left (by omega)]
  linear_combination hquad

private def FirstHeadValues (stem head : Piece) : Prop :=
  (∃ x y : Site, x ≠ y ∧ head.exc = {x, y}) ∧
    ∃ z ∈ stem.placed, z ∈ head.placed ∧ z ∉ stem.exc ∧ z ∉ head.exc ∧
      ∀ x ∈ head.exc, x ∈ stem.placed ∧ x ∈ head.placed ∧
        pieceVal head x - pieceVal stem x = pieceVal head z - pieceVal stem z + 1

private theorem firstHeadValues_move {stem head : Piece} (h : FirstHeadValues stem head) (t da : Site) :
    FirstHeadValues (mvx t da stem) (mvx t da head) := by
  obtain ⟨⟨a, b, hab, he⟩, z, hzs, hzh, hzse, hzhe, hv⟩ := h
  refine ⟨⟨a + t, b + t, fun h => hab (add_right_cancel h), ?_⟩,
    z + t, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · ext x
    rw [mem_exc_mvx, he]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add]
  · simpa [mem_placed_mvx] using hzs
  · simpa [mem_placed_mvx] using hzh
  · simpa [mem_exc_mvx] using hzse
  · simpa [mem_exc_mvx] using hzhe
  · obtain ⟨hxs, hxh, hdiff⟩ := hv (x - t) ((mem_exc_mvx _ _ _ _).1 hx)
    refine ⟨(mem_placed_mvx _ _ _ _).2 hxs, (mem_placed_mvx _ _ _ _).2 hxh, ?_⟩
    simp only [OddLevelTransport.pieceVal_mvx, add_sub_cancel_right]
    omega

private theorem lastStem_firstHead_move (R H : PartialOdometer) (P : Word) (k : ℕ)
    (off aff baseOff baseAff : Site) (plus : Bool) :
    ∃ t da, stemF R P off aff plus k = mvx t da (stemF R P baseOff baseAff plus 0) ∧
      headF R H P k off aff plus 0 = mvx t da (headF R H P 0 baseOff baseAff plus 0) := by
  let K := (evenKCoeff false plus true).1
  let t := off - baseOff + altOff P ((k : ℤ) • K)
  let da := aff - baseAff + altAff P ((k : ℤ) • K)
  have hOffZero : altOff P ((0 : ℤ) • K) = 0 := by simp [altOff, SurgicalAlt.coeffOff]
  have hAffZero : altAff P ((0 : ℤ) • K) = 0 := by simp [altAff, SurgicalAlt.coeffAffine]
  have stemOff : off + altOff P ((k : ℤ) • K) = baseOff + altOff P ((0 : ℤ) • K) + t := by
    rw [hOffZero]
    dsimp [t]
    abel
  have stemAff : aff + altAff P ((k : ℤ) • K) = baseAff + altAff P ((0 : ℤ) • K) + da := by
    rw [hAffZero]
    dsimp [da]
    abel
  refine ⟨t, da, ?_, ?_⟩
  · rw [stemF, stemF, mvx_std]
    exact std_eq _ _ _ _ _ stemOff stemAff
  · have hcoeff : hcf plus k 0 = (k : ℤ) • K + hcf plus 0 0 := by
      simp [hcf, cBf, K, add_assoc]
    have hoff : off + altOff P (hcf plus k 0) = baseOff + altOff P (hcf plus 0 0) + t := by
      rw [hcoeff, altOff_add]
      dsimp [t]
      abel
    have haff : aff + altAff P (hcf plus k 0) = baseAff + altAff P (hcf plus 0 0) + da := by
      rw [hcoeff, altAff_add]
      dsimp [da]
      abel
    refine piece_ext rfl hoff haff ?_
    ext x
    simp only [headF, Bool.and_true, beq_self_eq_true, if_true, Set.mem_setOf_eq, mvx, hoff, mem_img]
    have hh : x - (baseOff + altOff P (hcf plus 0 0) + t) = x - t - (baseOff + altOff P (hcf plus 0 0)) := by abel
    have hs : x - (off + altOff P ((k : ℤ) • (evenKCoeff false plus true).1)) =
        x - t - (baseOff + altOff P ((0 : ℤ) • (evenKCoeff false plus true).1)) := by
      rw [stemOff]
      abel
    rw [hh, hs]
    simp only [Nat.cast_zero]

private theorem lastStem_firstHead_at (R B H : PartialOdometer) (P : Word) (k : ℕ)
    (off aff : Site) (plus elong : Bool) :
    let ps := shapeL R B H P k off aff plus elong
    ps[k]? = some (stemF R P off aff plus k) ∧
    ps[k + (if plus then 3 else 2)]? = some (headF R H P k off aff plus 0) := by
  have hn := nhf_pos k elong
  constructor
  · unfold shapeL
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp)]
    simp
  · cases plus <;> simp [shapeL, bridgeL, enlL, List.getElem?_append_right, hn, Nat.add_assoc]

open EvenPlusBase LStepBaseMinus

private theorem plus_firstHeadValues (f : Word → JSlice) (n : ℕ)
    (hO : PaperBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).tOdd
      (f (List.replicate n Digit.two)).tEven)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).aOdd
      (f (List.replicate n Digit.two)).aEven) :
    FirstHeadValues (PP0 (fun u => (f u).tOdd) n) (PP3 (fun u => (f u).tOdd) (fun u => (f u).aOdd) n) := by
  let pO := fun u => (f u).tOdd
  let pE := fun u => (f u).tEven
  let aO := fun u => (f u).aOdd
  let aE := fun u => (f u).aEven
  have hn : (0 : ℤ) ≤ n := by positivity
  have hzS : ((1 : ℤ), (2 : ℤ)) ∈ (PP0 pO n).placed := by
    apply (P0_placed pO pE n hO _).2
    rw [mem_nstairF_explicit _ _ _ hn]
    norm_num
    omega
  have hzH : ((1 : ℤ), (2 : ℤ)) ∈ (PP3 pO aO n).placed := by
    apply (PP3_placed pO aO aE n hA _).2
    rw [mem_altTile_explicit]
    norm_num
    omega
  have hzE : ((1 : ℤ), (2 : ℤ)) ∉ (PP3 pO aO n).exc := by
    rw [PP3_exc_iff pO pE aO n hO]
    simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq]
    omega
  have hz := A03 pO pE aO aE n hO hA _ hzS hzH hzE
  simp only [kappaPlus, show (0 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide, if_false, add_zero] at hz
  refine ⟨⟨(2 * (n : ℤ) + 3, 2 * (n : ℤ) + 2), (2 * (n : ℤ) + 4, 2 * (n : ℤ) + 2), ?_, ?_⟩,
    (1, 2), hzS, hzH, by simp [PP0, stdPiece], hzE, fun x hx => ?_⟩
  · intro e
    have h := congrArg Prod.fst e
    change 2 * (n : ℤ) + 3 = 2 * (n : ℤ) + 4 at h
    omega
  · ext x
    rw [PP3_exc_iff pO pE aO n hO]
    obtain ⟨a, b⟩ := x
    simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    rw [mem_nstairF_explicit _ _ _ hn]
    omega
  obtain ⟨hxA, hxS⟩ := (PP3_exc_iff pO pE aO n hO x).1 hx
  have hs := (P0_placed pO pE n hO x).2 hxS
  have hh := (PP3_placed pO aO aE n hA x).2 (Or.inl (Or.inl (Or.inl hxA)))
  refine ⟨hs, hh, ?_⟩
  change pieceVal (PP3 pO aO n) x - pieceVal (PP0 pO n) x =
    pieceVal (PP3 pO aO n) (1, 2) - pieceVal (PP0 pO n) (1, 2) + 1
  have hvS : pieceVal (PP0 pO n) x = paperNearStairValue (2 * (n : ℤ) + 3) (x.1 - 1, x.2) :=
    P0_val pO pE n hO x hs
  rw [hvS, PP3_val pO aO aE n hA x hh, ← hz, sub_self, zero_add]
  have he := plus_excess n x.1 x.2 hn hxS hxA
  omega

private theorem minus_firstHeadValues (R E H Ea : PartialOdometer) (n : ℕ)
    (hO : PaperBaseCond (List.replicate n Digit.two) R E)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) :
    FirstHeadValues (mS R n) (mH0 R H n) := by
  let z : Site := (1, 2 * (n : ℤ) + 5)
  have hn : (0 : ℤ) ≤ n := by positivity
  have hzS : z ∈ (mS R n).placed := by
    apply (mS_placed R E n hO z).2
    rw [mem_nstairF_explicit _ _ _ hn]
    dsimp [z]
    omega
  have hzH : z ∈ (mH0 R H n).placed :=
    (mH0_placed R H Ea n hA z).2 (site_H0 n hn).1
  have hzE : z ∉ (mH0 R H n).exc := by
    rw [mH0_exc]
    exact fun he => (site_H0 n hn).2 he.1
  have hz := (pairs_short R E H Ea n hO hA).2.1 z hzS hzH (by simp [mS, stdPiece]) hzE
  refine ⟨⟨(0, 4 * (n : ℤ) + 8), (1, 4 * (n : ℤ) + 8), by simp, ?_⟩,
    z, hzS, hzH, by simp [mS, stdPiece], hzE, fun x hx => ?_⟩
  · ext x
    rw [mH0_exc]
    obtain ⟨a, b⟩ := x
    rw [mS_placed R E n hO]
    simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    rw [mem_nstairF_explicit _ _ _ hn]
    omega
  obtain ⟨hxA, hxS⟩ := (mH0_exc R H n x).1 hx
  have hs := (mS_placed R E n hO x).1 hxS
  have hh := (mH0_placed R H Ea n hA x).2 (Or.inl (Or.inl (Or.inl hxA)))
  refine ⟨hxS, hh, ?_⟩
  rw [mS_val R E n hO x hxS, mH0_val R H Ea n hA x hh]
  have he := minus_excess n x.1 x.2 hn hs hxA
  linarith

private theorem base_firstHeadValues (D : JointData) (f : Word → JSlice) (n : ℕ)
    (hO : PaperBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).tOdd
      (f (List.replicate n Digit.two)).tEven)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).aOdd
      (f (List.replicate n Digit.two)).aEven) (plus : Bool) :
    let P := List.replicate (n + 1) Digit.two
    let R := (f (List.replicate n Digit.two)).tOdd
    let H := (f (List.replicate n Digit.two)).aOdd
    FirstHeadValues (stemF R P (evenLInitOff P plus) (evenLInitAff P plus) plus 0)
      (headF R H P 0 (evenLInitOff P plus) (evenLInitAff P plus) plus 0) := by
  dsimp only
  cases plus
  · rw [eS, eH0]
    exact minus_firstHeadValues _ _ _ _ n hO hA
  · let P := List.replicate (n + 1) Digit.two
    let R := (f (List.replicate n Digit.two)).tOdd
    let H := (f (List.replicate n Digit.two)).aOdd
    let pO := fun u => (below f P u).tOdd
    let pE := fun u => (below f P u).tEven
    let aO := fun u => (below f P u).aOdd
    let aE := fun u => (below f P u).aEven
    have hshape := evenPieces_base_plus_elong D.S pO pE aO aE n
    change LStepAssembly.evenPs D f P true true = _ at hshape
    have hdouble := evenPs_double D f n 0 true true
    rw [wk0] at hdouble
    rw [hshape] at hdouble
    obtain ⟨hs, hh⟩ := lastStem_firstHead_at R D.S.oneO H P 0 (evenLInitOff P true)
      (evenLInitAff P true) true true
    rw [← hdouble] at hs hh
    have es : stemF R P (evenLInitOff P true) (evenLInitAff P true) true 0 = PP0 (fun u => (f u).tOdd) n := by
      simpa [PP0, pO, P, EvenBaseK0Unfold.below_two] using hs.symm
    have eh : headF R H P 0 (evenLInitOff P true) (evenLInitAff P true) true 0 =
        PP3 (fun u => (f u).tOdd) (fun u => (f u).aOdd) n := by
      simpa [PP3, aO, pO, P, EvenBaseK0Unfold.below_two] using hh.symm
    rw [es, eh]
    exact plus_firstHeadValues f n hO hA

/-- The first head of an even base-prefix correction has two exceptional sites. With the agreement constants, at each
of them the head is one unit above the last stem. -/
theorem even_base_first_head_exception (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (n k : ℕ) (plus elong : Bool)
    (hg : GoodBelow D f (wk (List.replicate (n + 1) Digit.two) k).length) :
    let ps := LStepAssembly.evenPs D f (wk (List.replicate (n + 1) Digit.two) k) plus elong
    ∀ κ, PiecesAgree ps κ → ∀ stem head : Piece, ps[k]? = some stem →
      ps[k + (if plus then 3 else 2)]? = some head →
      (∃ x y : Site, x ≠ y ∧ head.exc = {x, y}) ∧ ∀ x ∈ head.exc,
        x ∈ stem.placed ∧ x ∈ head.placed ∧
          pieceVal head x + κ (k + (if plus then 3 else 2)) = pieceVal stem x + κ k + 1 := by
  let P := List.replicate (n + 1) Digit.two
  let w := wk P k
  let R := (f (List.replicate n Digit.two)).tOdd
  let H := (f (List.replicate n Digit.two)).aOdd
  intro ps κ hag stem head hs hh
  have hg0 : GoodBelow D f P.length := fun u hu => hg u (by simp [wk, P] at hu ⊢; omega)
  obtain ⟨ho, ha⟩ := EvenBaseK0Unfold.base_two_conds D hS hA f n hg0
  have hp := base_firstHeadValues D f n ho ha plus
  obtain ⟨t, da, eS, eH⟩ := lastStem_firstHead_move R H P k (evenLInitOff w plus) (evenLInitAff w plus)
    (evenLInitOff P plus) (evenLInitAff P plus) plus
  have hp' := firstHeadValues_move hp t da
  rw [← eS, ← eH] at hp'
  obtain ⟨hsk, hhk⟩ := lastStem_firstHead_at R D.S.oneO H P k (evenLInitOff w plus) (evenLInitAff w plus) plus elong
  have hps : ps = shapeL R D.S.oneO H P k (evenLInitOff w plus) (evenLInitAff w plus) plus elong :=
    evenPs_double D f n k plus elong
  have es : stem = stemF R P (evenLInitOff w plus) (evenLInitAff w plus) plus k := by
    rw [hps, hsk, Option.some.injEq] at hs
    exact hs.symm
  have eh : head = headF R H P k (evenLInitOff w plus) (evenLInitAff w plus) plus 0 := by
    rw [hps, hhk, Option.some.injEq] at hh
    exact hh.symm
  rw [← es, ← eh] at hp'
  obtain ⟨he, z, hzS, hzH, hzSE, hzHE, hv⟩ := hp'
  refine ⟨he, fun x hx => ?_⟩
  obtain ⟨hxS, hxH, hdiff⟩ := hv x hx
  have hclean := hag _ _ _ _ hs hh z hzS hzH hzSE hzHE
  exact ⟨hxS, hxH, by omega⟩

end FLatticePaper.Tiles.EvenBasePrefixException
