import FLatticePaper.Tiles.WeakAltConstantBridge
import FLatticePaper.Tiles.AltCorrectedNodeEven
import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.TileTranslation

/-! # Central contacts of the even alternate closed path

The same closed-path constants give both doubled-pair agreements and the matching central first-vector relation. -/

namespace FLatticePaper.Tiles.WeakAltCentralContacts

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.TileTranslation
open FLatticePaper.Tiles.ChildGlue FLatticePaper.Tiles.SiteInduction FLatticePaper.Tiles.ClosedPathContacts
open FLatticePaper.Tiles.ClosedPathAssembly
open FLatticePaper.Tiles.ClosedPathAlt FLatticePaper.Tiles.ClosedPathAltSum
open FLatticePaper.Tiles.ClosedPathSum FLatticePaper.Tiles.StandardClause FLatticePaper.Tiles.AltCorrectedNodeEven
open FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

private theorem dot2_v1_odd (p : Fraction) :
    dot2 (p.num, -p.den) (texV1Odd p) = 0 := by
  simp only [dot2, texV1Odd]
  ring

private theorem dot2_add_right (a x y : Site) : dot2 a (x + y) = dot2 a x + dot2 a y := by
  simp only [dot2, Prod.fst_add, Prod.snd_add]
  ring

/-- The mixed contacts and doubled constant determine the even-first matched-copy constant difference. -/
theorem weak_alt_even_first_central_constant (p q : Fraction) (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd p) (texV2 p) (p.num, -p.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even q) (texV2 q) (q.num, -q.den))
    (κ : ℕ → ℤ)
    (h04 : Q.val (texV1Even q) + κ 0 = P.val 0 + κ 4)
    (h24 : P.val (texV1Odd p + texV2 p - e₂) + κ 4 =
      Q.val (texV1Even q - e₂) + dot2 (p.num, -p.den)
        (texV1Even q + (texV1Odd p + texV2 p - e₂)) + κ 1)
    (h03 : κ 3 - κ 0 = -h0 (texV2 p) - dot2 (p.num, -p.den) (texV2 p)) :
    κ 1 - κ 3 = -dot2 (p.num, -p.den) (texV1Odd p + texV1Even q) := by
  have p0 := hP.1.2
  have pD := hP.2.2.2.2.2.2.2.2
  have qU := hQ.2.2.2.1.2
  have qU' := hQ.2.2.1.2
  have hD : texV1Odd p + texV2 p + (1, -1) - e₁ = texV1Odd p + texV2 p - e₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
  rw [hD] at pD
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at p0 pD qU qU'
  have hA := dot2_v1_odd p
  have hZ : dot2 (p.num, -p.den) (texV1Even q + (texV1Odd p + texV2 p - e₂)) =
      dot2 (p.num, -p.den) (texV1Even q) + dot2 (p.num, -p.den) (texV2 p) + p.den := by
    unfold dot2 at hA ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    linear_combination hA
  rw [hZ] at h24
  rw [dot2_add_right, dot2_v1_odd]
  linarith [p0, pD, qU, qU', h04, h24, h03]

/-- The mixed contacts and doubled constant determine the odd-first matched-copy constant difference. -/
theorem weak_alt_odd_first_central_constant (p q : Fraction) (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd p) (texV2 p) (p.num, -p.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even q) (texV2 q) (q.num, -q.den))
    (κ : ℕ → ℤ)
    (h04 : Q.val 0 + κ 0 = P.val (texV1Odd p) + κ 4)
    (h24 : P.val (texV2 p + e₁) + κ 4 =
      Q.val e₁ + dot2 (p.num, -p.den) (texV2 p + e₁) + κ 1)
    (h03 : κ 3 - κ 0 = -h0 (texV2 p) - dot2 (p.num, -p.den) (texV2 p) -
      dot2 (p.num, -p.den) (texV1Even q)) :
    κ 3 - κ 1 = -dot2 (p.num, -p.den) (texV1Odd p + texV1Even q) := by
  have pA := hP.2.2.2.1.2
  have pB := hP.2.2.2.2.1.2
  have q0 := hQ.1.2
  have q1 := hQ.2.1.2
  simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at pA pB q0 q1
  have hZ : dot2 (p.num, -p.den) (texV2 p + e₁) = dot2 (p.num, -p.den) (texV2 p) + p.num := by
    simp only [dot2, Prod.fst_add, Prod.snd_add]
    ring
  rw [hZ] at h24
  rw [dot2_add_right, dot2_v1_odd]
  linarith [pA, pB, q0, q1, h04, h24, h03]


/-- The constants in the original offset order, read in the order of the retained copies. -/
def copyConstants (κ : ℕ → ℤ) : ℕ → ℤ := fun i => κ (evenCopyIdx i)

/-- The mixed and doubled agreements for the six original placed copies. -/
abbrev EvenAgreement (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  ClosedPathAgreement (altEvenD w) (altEvenR w) (tEvenSet u2) (tOddSet u1)
    (marksEven u2) (marksOdd u1) dblEven (placedAltEven w P.val Q.val (fun _ => 0)) κ

/-- The displacement between the matched central pieces is the first vector of the even child. -/
theorem central_displacement (w : Word) :
    texV1Even ((parentsAt w).current .even) =
      texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even := by
  ext <;> simp [texV1Even, texV1Odd, Parents.current, Parents.combine]

/-- The two marked contacts in the even-first arrangement, read using the same closed-path constants. -/
theorem even_first_contacts (w u1 u2 : Word) (hph : phase w ≠ 1)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (P Q : PartialOdometer) (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ) :
    Q.val (texV1Even (parentsAt w).even) + copyConstants κ 0 = P.val 0 + copyConstants κ 4 ∧
    P.val (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd - e₂) + copyConstants κ 4 =
      Q.val (texV1Even (parentsAt w).even - e₂) +
        dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den)
          (texV1Even (parentsAt w).even + (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd - e₂)) +
        copyConstants κ 1 := by
  obtain ⟨hD, hR, hAf, -⟩ := altEven_ef w hph
  obtain ⟨cP0, -, -, -, -, -, -, cPD'⟩ := corner_marks_odd u1
  obtain ⟨-, -, cQU', cQU, -, -, -, -⟩ := corner_marks_even u2
  rw [← hp] at cPD'
  rw [← hq] at cQU' cQU
  let A := texV1Odd (parentsAt w).odd
  let B := texV2 (parentsAt w).odd
  let U := texV1Even (parentsAt w).even
  let f := placedAltEven w P.val Q.val (fun _ => 0)
  have hm0 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 0 = shiftS (marksEven u2) 0 := by
    simp [pieceSet, hD]
  have hm2 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 2 = shiftS (marksEven u2) (A + B) := by
    simp [pieceSet, hD, A, B]
  have hm4 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 = shiftS (marksOdd u1) U := by
    simp [pieceSet, hD, hR, U]
  have m04 : U ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 0 ∧
      U ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 := by
    rw [hm0, hm4]
    exact ⟨mem_shift _ _ _ U cQU (by abel), mem_shift _ _ _ 0 cP0 (by abel)⟩
  have m24 : U + (A + B - e₂) ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 2 ∧
      U + (A + B - e₂) ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 := by
    rw [hm2, hm4]
    exact ⟨mem_shift _ _ _ (U - e₂) cQU' (by abel), mem_shift _ _ _ (A + B - e₂) cPD' (by abel)⟩
  have h0 : IsPiece (f 0) Q.val 0 0 0 := fun z => by simp [f, placedAltEven, hD, hAf]
  have h2 : IsPiece (f 2) Q.val (A + B) ((parentsAt w).odd.num, -(parentsAt w).odd.den) 0 :=
    fun z => by simp [f, placedAltEven, hD, hAf, A, B]
  have h4 : IsPiece (f 4) P.val U 0 0 := fun z => by simp [f, placedAltEven, hR, hAf, U]
  have a04 := hA.1 0 4 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
    (by simp [pieceFlag, altEvenD]) U m04.1 m04.2
  have a24 := hA.1 2 4 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
    (by simp [pieceFlag, altEvenD]) (U + (A + B - e₂)) m24.1 m24.2
  change f 0 U + κ 0 = f 4 U + κ 4 at a04
  change f 2 (U + (A + B - e₂)) + κ 2 = f 4 (U + (A + B - e₂)) + κ 4 at a24
  rw [piece_val h0 U U (by abel), piece_val h4 U 0 (by abel)] at a04
  rw [piece_val h2 (U + (A + B - e₂)) (U - e₂) (by abel),
    piece_val h4 (U + (A + B - e₂)) (A + B - e₂) (by abel)] at a24
  constructor
  · simpa [copyConstants, evenCopyIdx, dot2, A, B, U] using a04
  · simpa [copyConstants, evenCopyIdx, dot2, A, B, U] using a24.symm

/-- The two marked contacts in the odd-first arrangement, read using the same closed-path constants. -/
theorem odd_first_contacts (w u1 u2 : Word) (hph : phase w = 1)
    (hp : (parentsAt w).odd = fracOdd u1)
    (P Q : PartialOdometer) (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ) :
    Q.val 0 + copyConstants κ 0 = P.val (texV1Odd (parentsAt w).odd) + copyConstants κ 4 ∧
    P.val (texV2 (parentsAt w).odd + e₁) + copyConstants κ 4 =
      Q.val e₁ + dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den)
        (texV2 (parentsAt w).odd + e₁) + copyConstants κ 1 := by
  obtain ⟨hD, hR, hAf, -⟩ := altEven_of w hph
  obtain ⟨-, -, -, cPA, cPB1, -, -, -⟩ := corner_marks_odd u1
  obtain ⟨cQ0, cQ1, -, -, -, -, -, -⟩ := corner_marks_even u2
  rw [← hp] at cPA cPB1
  let A := texV1Odd (parentsAt w).odd
  let B := texV2 (parentsAt w).odd
  let f := placedAltEven w P.val Q.val (fun _ => 0)
  have hm0 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 0 = shiftS (marksEven u2) A := by
    simp [pieceSet, hD, A]
  have hm2 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 2 = shiftS (marksEven u2) B := by
    simp [pieceSet, hD, B]
  have hm4 : pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 = shiftS (marksOdd u1) 0 := by
    simp [pieceSet, hD, hR]
  have m04 : A ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 0 ∧
      A ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 := by
    rw [hm0, hm4]
    exact ⟨mem_shift _ _ _ 0 cQ0 (by abel), mem_shift _ _ _ A cPA (by abel)⟩
  have m24 : B + e₁ ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 2 ∧
      B + e₁ ∈ pieceSet (altEvenD w) (altEvenR w) (marksEven u2) (marksOdd u1) 4 := by
    rw [hm2, hm4]
    exact ⟨mem_shift _ _ _ e₁ cQ1 (by abel), mem_shift _ _ _ (B + e₁) cPB1 (by abel)⟩
  have h0 : IsPiece (f 0) Q.val A 0 0 := fun z => by simp [f, placedAltEven, hD, hAf, A]
  have h2 : IsPiece (f 2) Q.val B ((parentsAt w).odd.num, -(parentsAt w).odd.den) 0 :=
    fun z => by simp [f, placedAltEven, hD, hAf, B]
  have h4 : IsPiece (f 4) P.val 0 0 0 := fun z => by simp [f, placedAltEven, hR, hAf]
  have a04 := hA.1 0 4 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
    (by simp [pieceFlag, altEvenD]) A m04.1 m04.2
  have a24 := hA.1 2 4 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
    (by simp [pieceFlag, altEvenD]) (B + e₁) m24.1 m24.2
  change f 0 A + κ 0 = f 4 A + κ 4 at a04
  change f 2 (B + e₁) + κ 2 = f 4 (B + e₁) + κ 4 at a24
  rw [piece_val h0 A 0 (by abel), piece_val h4 A A (by abel)] at a04
  rw [piece_val h2 (B + e₁) e₁ (by abel), piece_val h4 (B + e₁) (B + e₁) (by abel)] at a24
  constructor
  · simpa [copyConstants, evenCopyIdx, dot2, A, B] using a04
  · simpa [copyConstants, evenCopyIdx, dot2, A, B] using a24.symm

/-- The even-first mixed contacts fix the difference of the matched central-copy constants. -/
theorem even_first_central_difference (w u1 u2 : Word) (hph : phase w ≠ 1)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0)) :
    κ 2 - κ 1 = -dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den)
      (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even) := by
  obtain ⟨h04, h24⟩ := even_first_contacts w u1 u2 hph hp hq P Q κ hA
  have h01' : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0) +
      (fun _ : ℕ => (0 : ℤ)) 0 - (fun _ : ℕ => (0 : ℤ)) 1 := by simpa using h01
  have h03' := WeakAltConstantBridge.even_first_doubled_constant w hph (fun _ => 0) κ h01'
  have h03 : copyConstants κ 3 - copyConstants κ 0 = -h0 (texV2 (parentsAt w).odd) -
      dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den) (texV2 (parentsAt w).odd) := by
    simpa [copyConstants, evenCopyIdx, affS, offsetA] using h03'
  have h := weak_alt_even_first_central_constant (parentsAt w).odd (parentsAt w).even P Q βP βQ
    hP hQ (copyConstants κ) h04 h24 h03
  simpa [copyConstants, evenCopyIdx] using h

/-- The odd-first mixed contacts fix the difference of the matched central-copy constants. -/
theorem odd_first_central_difference (w u1 u2 : Word) (hph : phase w = 1)
    (hp : (parentsAt w).odd = fracOdd u1)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd)) :
    κ 1 - κ 2 = -dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den)
      (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even) := by
  obtain ⟨h04, h24⟩ := odd_first_contacts w u1 u2 hph hp P Q κ hA
  have h01' : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd) +
      (fun _ : ℕ => (0 : ℤ)) 0 - (fun _ : ℕ => (0 : ℤ)) 1 := by simpa using h01
  have h03' := WeakAltConstantBridge.odd_first_doubled_constant w hph (fun _ => 0) κ h01'
  have h03 : copyConstants κ 3 - copyConstants κ 0 = -h0 (texV2 (parentsAt w).odd) -
      dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den) (texV2 (parentsAt w).odd) -
      dot2 ((parentsAt w).odd.num, -(parentsAt w).odd.den) (texV1Even (parentsAt w).even) := by
    simpa [copyConstants, evenCopyIdx, affS, offsetA] using h03'
  have h := weak_alt_odd_first_central_constant (parentsAt w).odd (parentsAt w).even P Q βP βQ
    hP hQ (copyConstants κ) h04 h24 h03
  simpa [copyConstants, evenCopyIdx] using h

private theorem piece_translate_equal (left right q : Site → ℤ) (s t a v : Site) (cL cR : ℤ)
    (hoff : t = s + v) (hleft : IsPiece left q s a 0) (hright : IsPiece right q t a 0)
    (hc : cR - cL = -dot2 a v) : ∀ x, right (x + v) + cR = left x + cL := by
  intro x
  rw [hright, hleft]
  have he : x + v - t = x - s := by rw [hoff]; abel
  rw [he, dot2_add_right]
  linarith

/-- At every first-vector translate, the even-first matched central pieces have equal placed values. -/
theorem even_first_central_values (w u1 u2 : Word) (hph : phase w ≠ 1)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0)) :
    ∀ x, placedAltEven w P.val Q.val (fun _ => 0) 2
      (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 2 =
      placedAltEven w P.val Q.val (fun _ => 0) 1 x + κ 1 := by
  obtain ⟨hD, -, hAf, hSh⟩ := altEven_ef w hph
  let a : Site := ((parentsAt w).odd.num, -(parentsAt w).odd.den)
  let X : Site := texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even
  let B : Site := texV2 (parentsAt w).odd
  let S : Site := shiftQ w
  have hsource : IsPiece (placedAltEven w P.val Q.val (fun _ => 0) 1) Q.val (S + 0) a 0 :=
    fun z => by simp [placedAltEven, hD, hAf, S, a]
  have htarget : IsPiece (placedAltEven w P.val Q.val (fun _ => 0) 2) Q.val
      (texV1Odd (parentsAt w).odd + B) a 0 := fun z => by simp [placedAltEven, hD, hAf, B, a]
  have hoff : texV1Odd (parentsAt w).odd + B = (S + 0) + X := by
    dsimp [B, S, X]
    rw [hSh]
    abel
  exact piece_translate_equal _ _ _ (S + 0) _ a X (κ 1) (κ 2) hoff hsource htarget
    (even_first_central_difference w u1 u2 hph hp hq P Q βP βQ hP hQ κ hA h01)

/-- At every first-vector translate, the odd-first matched central pieces have equal placed values. -/
theorem odd_first_central_values (w u1 u2 : Word) (hph : phase w = 1)
    (hp : (parentsAt w).odd = fracOdd u1)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (κ : ℕ → ℤ) (hA : EvenAgreement w u1 u2 P Q κ)
    (h01 : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd)) :
    ∀ x, placedAltEven w P.val Q.val (fun _ => 0) 1
      (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 1 =
      placedAltEven w P.val Q.val (fun _ => 0) 2 x + κ 2 := by
  obtain ⟨hD, -, hAf, hSh⟩ := altEven_of w hph
  let a : Site := ((parentsAt w).odd.num, -(parentsAt w).odd.den)
  let X : Site := texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even
  let A : Site := texV1Odd (parentsAt w).odd
  let B : Site := texV2 (parentsAt w).odd
  let S : Site := shiftQ w
  have hsource : IsPiece (placedAltEven w P.val Q.val (fun _ => 0) 2) Q.val B a 0 :=
    fun z => by simp [placedAltEven, hD, hAf, B, a]
  have htarget : IsPiece (placedAltEven w P.val Q.val (fun _ => 0) 1) Q.val (S + A) a 0 :=
    fun z => by simp [placedAltEven, hD, hAf, S, A, a]
  have hoff : S + A = B + X := by
    dsimp [S, A, B, X]
    rw [hSh]
    abel
  exact piece_translate_equal _ _ _ B (S + A) a X (κ 2) (κ 1) hoff hsource htarget
    (odd_first_central_difference w u1 u2 hph hp P Q βP βQ hP hQ κ hA h01)

/-- The original even-first closed-path witness also agrees across the matched central translate. -/
theorem even_first_closed_with_central (w u1 u2 : Word) (hph : phase w ≠ 1)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) P.val)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) Q.val)
    (hk : ∀ x, x ∈ tEvenSet u2 → x + shiftQ w ∈ tEvenSet u2 →
      Q.val (x + shiftQ w) - Q.val x - dot2 (affS w) x = AltShiftValues.shiftQConstant w)
    (hcompat : AltMixedCompatEven w u1 u2 (placedAltEven w P.val Q.val (fun _ => 0))) :
    ∃ κ : ℕ → ℤ, EvenAgreement w u1 u2 P Q κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant w -
        dot2 (affS w) (shiftQ w + (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd)) ∧
      ∀ x, placedAltEven w P.val Q.val (fun _ => 0) 2
        (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 2 =
        placedAltEven w P.val Q.val (fun _ => 0) 1 x + κ 1 := by
  have hcP := ClosedPathStandard.cornerDiffs_odd u1 (oddTile u1) P.val hRP
  have hcQ := ClosedPathStandard.cornerDiffs_even u2 (evenTile u2) Q.val hRQ
  rw [← hp] at hcP
  rw [← hq] at hcQ
  obtain ⟨κ, hA, h01, h23⟩ := altClosedPathEven_ef_exact w u1 u2 hph hp hq P.val Q.val (fun _ => 0)
    hcP hcQ (AltShiftValues.shiftQConstant w) hk hcompat
  have h01' : κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0) := by simpa using h01
  have h23' : κ 3 - κ 2 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd)) := by simpa using h23
  exact ⟨κ, hA, h01', h23', even_first_central_values w u1 u2 hph hp hq P Q βP βQ hP hQ κ hA h01'⟩

/-- The original odd-first closed-path witness also agrees across the matched central translate. -/
theorem odd_first_closed_with_central (w u1 u2 : Word) (hph : phase w = 1)
    (hp : (parentsAt w).odd = fracOdd u1) (hq : (parentsAt w).even = fracEven u2)
    (P Q : PartialOdometer) (βP βQ : ℤ)
    (hP : StdCornerValues P 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
      ((parentsAt w).odd.num, -(parentsAt w).odd.den))
    (hQ : StdCornerValues Q 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
      ((parentsAt w).even.num, -(parentsAt w).even.den))
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) P.val)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) Q.val)
    (hk : ∀ x, x ∈ tEvenSet u2 → x + shiftQ w ∈ tEvenSet u2 →
      Q.val (x + shiftQ w) - Q.val x - dot2 (affS w) x = AltShiftValues.shiftQConstant w)
    (hcompat : AltMixedCompatEven w u1 u2 (placedAltEven w P.val Q.val (fun _ => 0))) :
    ∃ κ : ℕ → ℤ, EvenAgreement w u1 u2 P Q κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
        dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + texV2 (parentsAt w).odd) ∧
      ∀ x, placedAltEven w P.val Q.val (fun _ => 0) 1
        (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 1 =
        placedAltEven w P.val Q.val (fun _ => 0) 2 x + κ 2 := by
  have hcP := ClosedPathStandard.cornerDiffs_odd u1 (oddTile u1) P.val hRP
  have hcQ := ClosedPathStandard.cornerDiffs_even u2 (evenTile u2) Q.val hRQ
  rw [← hp] at hcP
  rw [← hq] at hcQ
  obtain ⟨κ, hA, h01, h23⟩ := altClosedPathEven_of_exact w u1 u2 hph hp hq P.val Q.val (fun _ => 0)
    hcP hcQ (AltShiftValues.shiftQConstant w) hk hcompat
  have h01' : κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd) := by simpa using h01
  have h23' : κ 3 - κ 2 = AltShiftValues.shiftQConstant w -
      dot2 (affS w) (shiftQ w + texV2 (parentsAt w).odd) := by simpa using h23
  exact ⟨κ, hA, h01', h23', odd_first_central_values w u1 u2 hph hp P Q βP βQ hP hQ κ hA h01'⟩

/-- Both registers are evaluated from the unrestricted family below the child word. -/
theorem below_parent_reduction (f : Word → JSlice) (w u1 u2 : Word)
    (hr : regsAt w = (some u1, some u2)) :
    below f w u1 = f u1 ∧ below f w u2 = f u2 := by
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have l1 := JointInduction.regsAt_lt w u1 (Or.inl hr1)
  have l2 := JointInduction.regsAt_lt w u2 (Or.inr hr2)
  exact ⟨JointRot.below_of_lt f w u1 l1, JointRot.below_of_lt f w u2 l2⟩

/-- The normalised parent corner values and anchored respects follow from the good family below the child. -/
theorem parent_data_of_goodBelow (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hAlt : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow D f w.length) (hr : regsAt w = (some u1, some u2)) :
    ∃ βP βQ : ℤ,
      StdCornerValues (f u1).tOdd 0 βP (texV1Odd (parentsAt w).odd) (texV2 (parentsAt w).odd)
        ((parentsAt w).odd.num, -(parentsAt w).odd.den) ∧
      StdCornerValues (f u2).tEven 0 βQ (texV1Even (parentsAt w).even) (texV2 (parentsAt w).even)
        ((parentsAt w).even.num, -(parentsAt w).even.den) ∧
      RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val ∧
      RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val := by
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have l1 := JointInduction.regsAt_lt w u1 (Or.inl hr1)
  have l2 := JointInduction.regsAt_lt w u2 (Or.inr hr2)
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 hr1
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 hr2
  obtain ⟨βP, hdP, hP, -⟩ := AltSevenFamily.regOdd_data D hS hAlt f _ hg u1 l1
  obtain ⟨βQ, hdQ, hQ, -⟩ := AltSevenFamily.regEven_data D hS hAlt f _ hg u2 l2
  have hRP := (WeakStepAssembly.slice_respects D f u1 (hg u1 l1).1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 (hg u2 l2).1).2
  rw [hdP] at hRP
  rw [hdQ] at hRQ
  rw [← hp] at hP
  rw [← hq] at hQ
  exact ⟨βP, βQ, hP, hQ, hRP, hRQ⟩

/-- The even-register shift defect follows from the good family with the prescribed constant. -/
theorem shift_condition_of_goodBelow (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hAlt : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hr : regsAt w = (some u1, some u2)) :
    ∀ x, x ∈ tEvenSet u2 → x + shiftQ w ∈ tEvenSet u2 →
      (f u2).tEven.val (x + shiftQ w) - (f u2).tEven.val x - dot2 (affS w) x =
        AltShiftValues.shiftQConstant w := by
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  exact AltShiftFamily.shift_Q_family_on_evenTile D hS hAlt f w u2 hg hw hr2

/-- A good family supplies the mixed agreement input used in the even closed path. -/
theorem mixed_condition_of_goodBelow (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hAlt : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hr : regsAt w = (some u1, some u2)) :
    AltMixedCompatEven w u1 u2 (placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0)) :=
  (MixedCompatGeneral.alt_mixed D hS hAlt f w u1 u2 hg hw hr (fun _ => 0)).2

/-- The good family supplies one even-first closed-path witness with all agreements and central translation equality. -/
theorem goodBelow_even_first_closed_with_central (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hAlt : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hr : regsAt w = (some u1, some u2))
    (hph : phase w ≠ 1) :
    ∃ κ : ℕ → ℤ, EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant w -
        dot2 (affS w) (shiftQ w + (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd)) ∧
      ∀ x, placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 2
        (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 2 =
        placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 1 x + κ 1 := by
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 hr1
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 hr2
  obtain ⟨βP, βQ, hP, hQ, hRP, hRQ⟩ := parent_data_of_goodBelow D hS hAlt f w u1 u2 hg hr
  exact even_first_closed_with_central w u1 u2 hph hp hq (f u1).tOdd (f u2).tEven βP βQ hP hQ hRP hRQ
    (shift_condition_of_goodBelow D hS hAlt f w u1 u2 hg hw hr)
    (mixed_condition_of_goodBelow D hS hAlt f w u1 u2 hg hw hr)

/-- The good family supplies one odd-first closed-path witness with all agreements and central translation equality. -/
theorem goodBelow_odd_first_closed_with_central (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hAlt : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow D f w.length) (hw : ¬ IsBase w) (hr : regsAt w = (some u1, some u2))
    (hph : phase w = 1) :
    ∃ κ : ℕ → ℤ, EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant w -
        dot2 (affS w) (shiftQ w + texV1Odd (parentsAt w).odd) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant w - dot2 (affS w) (shiftQ w + texV2 (parentsAt w).odd) ∧
      ∀ x, placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 1
        (x + (texV1Odd (parentsAt w).odd + texV1Even (parentsAt w).even)) + κ 1 =
        placedAltEven w (f u1).tOdd.val (f u2).tEven.val (fun _ => 0) 2 x + κ 2 := by
  have hr1 : (regsAt w).1 = some u1 := by rw [hr]
  have hr2 : (regsAt w).2 = some u2 := by rw [hr]
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 hr1
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 hr2
  obtain ⟨βP, βQ, hP, hQ, hRP, hRQ⟩ := parent_data_of_goodBelow D hS hAlt f w u1 u2 hg hr
  exact odd_first_closed_with_central w u1 u2 hph hp hq (f u1).tOdd (f u2).tEven βP βQ hP hQ hRP hRQ
    (shift_condition_of_goodBelow D hS hAlt f w u1 u2 hg hw hr)
    (mixed_condition_of_goodBelow D hS hAlt f w u1 u2 hg hw hr)

end FLatticePaper.Tiles.WeakAltCentralContacts
