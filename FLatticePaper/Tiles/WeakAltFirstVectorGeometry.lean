import FLatticePaper.Tiles.AltLatticeCorrO
import FLatticePaper.Tiles.AltItem4Rot
import FLatticePaper.Tiles.AltShiftFamily
import FLatticePaper.Tiles.AltItem4Text
import FLatticePaper.Tiles.StdPseudoAnchoredSets
import FLatticePaper.Tiles.VLinVertical

/-! # First-vector overlap of an even alternate child

Rotation sends the even child's first lattice vector to the odd child's second vector.
The corrected odd-child classification therefore gives the three overlap branches in the
rotated frame, without any hypothesis on an odometer.
-/

namespace FLatticePaper.Tiles.WeakAltMixedSeams

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (Tile IsBase stateAt swapW shift mem_shift)
open FLatticePaper.Tiles.SiteInduction (InH)
open JointFamily

/-- Rotating a register tile back carries its bottom lattice overlap to the vertical lattice overlap. -/
private theorem rotate_overlap_frame (R T : Tile) (X Y x : Site)
    (hrot : Standard.rot R = shift T ((0, 1) - X))
    (hvec : mulI Y = -X) :
    let z : Site := (x.2 + 1, -x.1)
    (z ∈ R ↔ x + X ∈ T) ∧ (z + Y ∈ R ↔ x ∈ T) := by
  dsimp only
  let z : Site := (x.2 + 1, -x.1)
  have hz : mulI z = x + (0, 1) := by
    ext <;> simp [z, mulI]
  have hzy : mulI (z + Y) = x + (0, 1) - X := by
    calc
      _ = mulI z + mulI Y := by
        ext <;> simp [mulI]
        all_goals omega
      _ = _ := by rw [hz, hvec]; abel
  have rh (y : Site) : y ∈ R ↔ mulI y ∈ Standard.rot R := by
    rw [Standard.mem_rot]
    simp [mulI]
  change (z ∈ R ↔ x + X ∈ T) ∧ (z + Y ∈ R ↔ x ∈ T)
  constructor
  · rw [rh, hrot, mem_shift, hz]
    have h : (x + (0, 1)) - ((0, 1) - X) = x + X := by abel
    rw [h]
  · rw [rh, hrot, mem_shift, hzy]
    have h : (x + (0, 1) - X) - ((0, 1) - X) = x := by abel
    rw [h]

/-- The mixed pairs use the vertical period overlap of both standard registers. -/
theorem mixed_parent_periods (w : Word) (hw : ¬ IsBase w) (x : Site) :
    let P := (stateAt w).tOdd
    let Q := (stateAt w).tEven
    let A := texV1Odd (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    ((phase w ≠ 1) → x ∈ Q → x + A ∈ P → x ∈ P ∧ x + U ∈ Q) ∧
      ((phase w = 1) → x ∈ P → x + U ∈ Q → x ∈ Q ∧ x + A ∈ P) := by
  let w' := swapW w
  have hw' : ¬ IsBase w' := Standard.nonbase_swap hw
  let P := (stateAt w).tOdd
  let Q := (stateAt w).tEven
  let P' := (stateAt w').tEven
  let Q' := (stateAt w').tOdd
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  let p' := (parentsAt w').even
  let q' := (parentsAt w').odd
  let A := texV1Odd p
  let U := texV1Even q
  let z : Site := (x.2 + 1, -x.1)
  have hph : phase w' = phase w := Standard.phase_swapW w
  have hpr : p' = p.rotate := by
    change (parentsAt (swapW w)).even = _
    rw [Standard.parentsAt_swapW]
    rfl
  have hqr : q' = q.rotate := by
    change (parentsAt (swapW w)).odd = _
    rw [Standard.parentsAt_swapW]
    rfl
  obtain ⟨-, -, -, -, hp, hq, -⟩ := AltPieces.parents_facts hw
  have hP : Standard.rot P' = shift P ((0, 1) - A) := by
    have hr := ((Standard.good_and_rot w').2.2).resolve_left (fun h => hw' (Or.inr (Or.inr h)))
    change Standard.rot P' = shift (stateAt (swapW w')).tOdd (Standard.tF p') at hr
    have hT : Standard.tF p' = (0, 1) - A := by
      rw [hpr, Fraction.rotate_of_odd hp]
      ext <;> simp [Standard.tF, Standard.tV, A, p, texV1Odd] <;> omega
    simpa only [w', StandardHalfTurn.swapW_swapW, hT] using hr
  have hQ : Standard.rot Q' = shift Q ((0, 1) - U) := by
    have hr := ((Standard.good_and_rot w').2.1).resolve_left (fun h => hw' (Or.inr (Or.inl h)))
    change Standard.rot Q' = shift (stateAt (swapW w')).tEven (Standard.tF q') at hr
    have hT : Standard.tF q' = (0, 1) - U := by
      rw [hqr, Fraction.rotate_of_even hq]
      ext <;> simp [Standard.tF, Standard.tV, U, q, texV1Even] <;> omega
    simpa only [w', StandardHalfTurn.swapW_swapW, hT] using hr
  have hYP : mulI (texV2 p') = -A := by
    rw [hpr, Fraction.rotate_of_odd hp]
    ext <;> simp [texV2, mulI, A, p, texV1Odd] <;> omega
  have hYQ : mulI (texV2 q') = -U := by
    rw [hqr, Fraction.rotate_of_even hq]
    ext <;> simp [texV2, mulI, U, q, texV1Even] <;> omega
  have hPm := rotate_overlap_frame P' P A (texV2 p') x hP hYP
  have hQm := rotate_overlap_frame Q' Q U (texV2 q') x hQ hYQ
  change (z ∈ P' ↔ x + A ∈ P) ∧ (z + texV2 p' ∈ P' ↔ x ∈ P) at hPm
  change (z ∈ Q' ↔ x + U ∈ Q) ∧ (z + texV2 q' ∈ Q' ↔ x ∈ Q) at hQm
  have hhp (t : Site) : t ∈ P' ↔ InH p' t := AltGlueOdd.mem_tEven_iff hw' t
  have hhq (t : Site) : t ∈ Q' ↔ InH q' t := AltGlueOdd.mem_tOdd_iff hw' t
  obtain ⟨hqPos, hqLt, hpPos, hpLt, -, -, hdet⟩ := AltPieces.parents_facts hw'
  change 0 < q'.num at hqPos
  change q'.num < q'.den at hqLt
  change 0 < p'.num at hpPos
  change p'.num < p'.den at hpLt
  change q'.num * p'.den - p'.num * q'.den = (if phase w' = 1 then 1 else -1) at hdet
  have rp : (⟨p'.num, p'.den⟩ : Fraction) = p' := by cases p'; rfl
  have rq : (⟨q'.num, q'.den⟩ : Fraction) = q' := by cases q'; rfl
  change ((phase w ≠ 1) → x ∈ Q → x + A ∈ P → x ∈ P ∧ x + U ∈ Q) ∧
    ((phase w = 1) → x ∈ P → x + U ∈ Q → x ∈ Q ∧ x + A ∈ P)
  constructor
  · intro hh hxQ hxPA
    have he : q'.num * p'.den - p'.num * q'.den = -1 := by simpa [hph, hh] using hdet
    have hzP := (hhp z).1 (hPm.1.2 hxPA)
    have hzQ := (hhq _).1 (hQm.2.2 hxQ)
    have hc := AltLatticeOddW.contact_facts q'.num q'.den p'.num p'.den
      ⟨hqPos, hqLt⟩ ⟨hpPos, hpLt⟩ he z.1 z.2
      (by simpa only [rp, Prod.mk.eta] using hzP)
      (by simpa only [rq, Prod.mk.eta] using hzQ)
    rw [rp, rq, Prod.mk.eta] at hc
    exact ⟨hPm.2.1 ((hhp _).2 hc.1), hQm.1.1 ((hhq _).2 hc.2)⟩
  · intro hh hxP hxQU
    have he : p'.num * q'.den - q'.num * p'.den = -1 := by
      rw [hph, if_pos hh] at hdet
      linarith
    have hzQ := (hhq z).1 (hQm.1.2 hxQU)
    have hzP := (hhp _).1 (hPm.2.2 hxP)
    have hc := AltLatticeOddW.contact_facts p'.num p'.den q'.num q'.den
      ⟨hpPos, hpLt⟩ ⟨hqPos, hqLt⟩ he z.1 z.2
      (by simpa only [rq, Prod.mk.eta] using hzQ)
      (by simpa only [rp, Prod.mk.eta] using hzP)
    rw [rp, rq, Prod.mk.eta] at hc
    exact ⟨hQm.2.1 ((hhq _).2 hc.1), hPm.1.1 ((hhp _).2 hc.2)⟩

private theorem h0_rot_shift (z : Site) : h0 (mulI z - ((0, 1) : Site)) = -h0 z := by
  have h := four_mul_centeredQuarterTurnCorrection (mulI z - (0, 1))
  have h' := four_mul_centeredQuarterTurnCorrection z
  have hp : ((mulI z - ((0, 1) : Site)).1 + (mulI z - ((0, 1) : Site)).2) % 2 =
      1 - (z.1 + z.2) % 2 := by simp [mulI]; omega
  rw [hp] at h
  simp only [mulI, Prod.fst_sub, Prod.snd_sub, sub_zero] at h
  simp only [h0, mulI]
  nlinarith only [h, h']

/-- In first-tile normalization the height on the right lattice overlap is the rotated bottom-walk height. -/
theorem right_overlap_value (o r : PartialOdometer) (X Y : Site) (β βr : ℤ)
    (hrotDom : Standard.rot r.dom = shift o.dom ((0, 1) - X))
    (hvec : mulI Y = -X)
    (hrot : TileRotation o r X)
    (hn : FirstTileNormal o 0 β) (hnr : FirstTileNormal r 0 βr)
    (hX : o.val X = β)
    (hbot : ∀ y ∈ r.dom, y + Y ∈ r.dom → r.val y = βr) :
    ∀ x ∈ o.dom, x + X ∈ o.dom → o.val (x + X) + h0 x = β := by
  intro x hx hxX
  let y : Site := (x.2 + 1, -x.1)
  have hf := rotate_overlap_frame r.dom o.dom X Y x hrotDom hvec
  have hy : y ∈ r.dom := hf.1.2 hxX
  have hyY : y + Y ∈ r.dom := hf.2.2 hx
  have hbase : (1, 0) ∈ tileShape ZTile.one := by decide
  obtain ⟨hm, hv⟩ := hnr (1, 0) hbase
  have h1 : r.val (1, 0) = βr := by
    simp [normed, dotS, zTileOdo, oneOdometer] at hv
    omega
  obtain ⟨C, hC⟩ := JointRot.rawRot_of_tileRotation_slopes o r X hrot ⟨β, hn⟩ ⟨βr, hnr⟩
  have hc := (hC (1, 0) hm).2
  have hcpos : mulI ((1, 0) : Site) + (X - (0, 1)) = X := by ext <;> simp [mulI]
  have hm0 : h0 ((1, 0) : Site) = 0 := by norm_num [h0, centeredQuarterTurnCorrection, chooseTwo]
  rw [h1, hcpos, hX, hm0] at hc
  have hyc := (hC y hy).2
  have hpos : mulI y + (X - (0, 1)) = x + X := by ext <;> simp [y, mulI]
  have hyx : mulI y - (0, 1) = x := by ext <;> simp [y, mulI]
  have hH := h0_rot_shift y
  rw [hyx] at hH
  rw [hbot y hy hyY, hpos] at hyc
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at hc hyc
  omega

/-- Comparing both registers on their normalized right and left lattice overlaps gives the common seam value. -/
theorem mixed_seam_value (P Q : PartialOdometer) (A U x : Site) (βP βQ cP cQ : ℤ)
    (hP : P.val (x + A) + h0 x = βP)
    (hQ : Q.val (x + U) + h0 x = βQ)
    (hPerQ : Q.val (x + U) = Q.val x)
    (hConst : βP + cP = βQ + cQ) :
    P.val (x + A) + cP = Q.val x + cQ := by
  omega

end FLatticePaper.Tiles.WeakAltMixedSeams

namespace FLatticePaper.Tiles.WeakAltFirstVectorGeometry

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (Tile shift mem_shift stateAt IsBase swapW)
open FLatticePaper.Tiles.SurgicalAltTiles (altOddTile altEvenTile)
open FLatticePaper.Tiles.AltItem4 (latV)

/-- The fixed-frame quarter turn from an even alternate to the swapped odd alternate. -/
def toOddFrame (w : Word) (x : Site) : Site := mulI x + AltRotStep.tauE w

/-- Rotation carries every point of an even alternate to the odd alternate at the swapped word. -/
theorem toOddFrame_mem (w : Word) (x : Site)
    (hx : x ∈ altEvenTile AltRotStep.B w) :
    toOddFrame w x ∈ altOddTile AltRotStep.B (swapW w) := by
  have hrot := (AltRotStep.altRot w).2
  rw [← hrot, mem_shift]
  have he : toOddFrame w x - AltRotStep.tauE w = mulI x := by
    simp [toOddFrame]
  rw [he, Standard.mem_rot]
  simpa [mulI] using hx

/-- The first even-child vector becomes the second odd-child vector under rotation. -/
theorem toOddFrame_first (w : Word) (x : Site) :
    toOddFrame w (x + latV w true 1 0) =
      toOddFrame w x + latV (swapW w) false 0 1 := by
  have h := AltItem4.latV_rot_even w 1 0
  have hv : mulI (latV w true 1 0) = latV (swapW w) false 0 1 := by
    simpa using h
  rw [← hv]
  ext <;> simp [toOddFrame, mulI] <;> ring

/-- The three actual copy branches of a corrected even alternate overlap, in the rotated frame. -/
theorem classify_first_rotated (u : Word) (hw : ¬ IsBase (u ++ [Digit.three])) (x : Site)
    (hx : x ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hxv : x + latV (u ++ [Digit.three]) true 1 0 ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let w' := swapW w
    let y := toOddFrame w x
    let v := latV w' false 0 1
    let p := (parentsAt w').odd
    let q := (parentsAt w').even
    let o := (phase w' == 1)
    y ∈ shift (stateAt w').tOdd (AltRotStep.offP0 o p q .dsP1Plus) ∨
      (y ∈ shift (stateAt w').tEven (AltRotStep.offP0 o p q .q1Plus) ∧
        y + v ∈ shift (stateAt w').tOdd (AltRotStep.offP0 o p q .dsP1Minus)) ∨
      (y ∈ shift (stateAt w').tOdd
          (AltRotStep.shP o p q + AltRotStep.offP0 o p q .dsP1Plus) ∧
        y + v ∈ shift (stateAt w').tEven (AltRotStep.offP0 o p q .q1Minus)) := by
  let w := u ++ [Digit.three]
  have hsw : swapW w = swapW u ++ [Digit.two] := Standard.swapW_snoc_three u
  have hw' : ¬ IsBase (swapW u ++ [Digit.two]) := by
    rw [← hsw]
    exact Standard.nonbase_swap hw
  have hy := toOddFrame_mem w x hx
  have hyv := toOddFrame_mem w (x + latV w true 1 0) hxv
  rw [toOddFrame_first] at hyv
  have hc := AltLatticeCorrO.classify_W2 (swapW u) hw' (toOddFrame w x)
    (by simpa only [← hsw] using hy) (by simpa only [← hsw] using hyv)
  simpa only [← hsw] using hc

/-- A full even-register copy in the order `Q+1`, `Q+2`, `Q-1`, `Q-2`. -/
def evenQCopy (w : Word) (i : ℕ) : Tile :=
  shift (stateAt w).tEven
    ((AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD i 0)

/-- A full odd-register copy in the order `P+`, `P-`. -/
def evenPCopy (w : Word) (i : ℕ) : Tile :=
  shift (stateAt w).tOdd
    ((AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD i 0)

/-- A full odd-register copy of the rotated alternate child. -/
def oddPCopy (w : Word) (i : ℕ) : Tile :=
  shift (stateAt w).tOdd
    ((AltPieces.oddPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD i 0)

/-- A full even-register copy of the rotated alternate child. -/
def oddQCopy (w : Word) (i : ℕ) : Tile :=
  shift (stateAt w).tEven
    ((AltPieces.oddQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD i 0)

private def qRotateIndex : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | _ => 0

private def pRotateIndex : ℕ → ℕ
  | 0 => 1
  | _ => 0

/-- In the even-first phase, rotation identifies the four individual doubled copies. -/
private theorem rot_even_qcopy (w : Word) (hw : ¬ IsBase w) (hph : phase w ≠ 1)
    (i : ℕ) (hi : i < 4) :
    shift (Standard.rot (evenQCopy w i)) (AltRotStep.tauE w) =
      oddPCopy (swapW w) (qRotateIndex i) := by
  have h2 : ¬ ∀ d ∈ w, d = Digit.two := fun h => hw (Or.inr (Or.inr h))
  have hr := ((Standard.good_and_rot w).2.2).resolve_left h2
  have hp := (parentsAt_valid w).odd_parity
  have hq := (parentsAt_valid w).even_parity
  have heven : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  have hb : (phase w == 1) = false := by simpa using hph
  unfold evenQCopy oddPCopy
  rw [Standard.rot_shift, hr, Standard.shift_shift, Standard.shift_shift]
  congr 1
  interval_cases i <;>
    simp [AltPieces.evenQOffs, AltPieces.oddPOffs, qRotateIndex, Standard.parentsAt_swapW, Parents.rotate,
      Standard.phase_swapW, hb, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq,
      AltRotStep.tauE, AltRotStep.tauEven, AltRotStep.tauLong, AltRotStep.offQ0,
      AltRotStep.offP0, AltRotStep.shQ, AltRotStep.shP, SurgicalAlt.coeffOff,
      SurgicalAlt.altQ0Coeff, SurgicalAlt.altP0Coeff, SurgicalDict.altShifts,
      Standard.tF, Standard.tV, texV1Odd, texV1Even, texV2, mulI] <;>
    (try constructor) <;> omega

/-- In the even-first phase, rotation identifies the two individual plain copies. -/
private theorem rot_even_pcopy (w : Word) (hw : ¬ IsBase w) (hph : phase w ≠ 1)
    (i : ℕ) (hi : i < 2) :
    shift (Standard.rot (evenPCopy w i)) (AltRotStep.tauE w) =
      oddQCopy (swapW w) (pRotateIndex i) := by
  have h3 : ¬ ∀ d ∈ w, d = Digit.three := fun h => hw (Or.inr (Or.inl h))
  have hr := ((Standard.good_and_rot w).2.1).resolve_left h3
  have hp := (parentsAt_valid w).odd_parity
  have hq := (parentsAt_valid w).even_parity
  have heven : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  have hb : (phase w == 1) = false := by simpa using hph
  unfold evenPCopy oddQCopy
  rw [Standard.rot_shift, hr, Standard.shift_shift, Standard.shift_shift]
  congr 1
  interval_cases i <;>
    simp [AltPieces.evenPOffs, AltPieces.oddQOffs, pRotateIndex, Standard.parentsAt_swapW, Parents.rotate,
      Standard.phase_swapW, hb, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq,
      AltRotStep.tauE, AltRotStep.tauEven, AltRotStep.tauLong, AltRotStep.offQ0,
      AltRotStep.offP0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      SurgicalAlt.altP0Coeff, Standard.tF, Standard.tV, texV1Odd, texV1Even, texV2, mulI] <;>
    (try constructor) <;> omega

private theorem mem_rotated_copy (w : Word) (T U : Tile) (x : Site)
    (h : shift (Standard.rot T) (AltRotStep.tauE w) = U) :
    toOddFrame w x ∈ U ↔ x ∈ T := by
  rw [← h, mem_shift]
  have he : toOddFrame w x - AltRotStep.tauE w = mulI x := by simp [toOddFrame]
  rw [he, Standard.mem_rot]
  simp [mulI]

/-- Every first-vector overlap is carried by the central doubled pair or one of two mixed seams. -/
theorem classify_first_even (u : Word) (hw : ¬ IsBase (u ++ [Digit.three]))
    (hph : phase (u ++ [Digit.three]) ≠ 1) (x : Site)
    (hx : x ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hxv : x + latV (u ++ [Digit.three]) true 1 0 ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let v := latV w true 1 0
    (x ∈ evenQCopy w 1 ∧ x + v ∈ evenQCopy w 2) ∨
      (x ∈ evenQCopy w 0 ∧ x + v ∈ evenPCopy w 0) ∨
      (x ∈ evenPCopy w 1 ∧ x + v ∈ evenQCopy w 3) := by
  let w := u ++ [Digit.three]
  let v := latV w true 1 0
  have hc := classify_first_rotated u hw x hx hxv
  change toOddFrame w x ∈ oddPCopy (swapW w) 0 ∨
      (toOddFrame w x ∈ oddQCopy (swapW w) 0 ∧
        toOddFrame w x + latV (swapW w) false 0 1 ∈ oddPCopy (swapW w) 2) ∨
      (toOddFrame w x ∈ oddPCopy (swapW w) 1 ∧
        toOddFrame w x + latV (swapW w) false 0 1 ∈ oddQCopy (swapW w) 1) at hc
  simp only [← toOddFrame_first] at hc
  have hq (i : ℕ) (hi : i < 4) (z : Site) :
      toOddFrame w z ∈ oddPCopy (swapW w) (qRotateIndex i) ↔ z ∈ evenQCopy w i :=
    mem_rotated_copy w _ _ z (rot_even_qcopy w hw hph i hi)
  have hp (i : ℕ) (hi : i < 2) (z : Site) :
      toOddFrame w z ∈ oddQCopy (swapW w) (pRotateIndex i) ↔ z ∈ evenPCopy w i :=
    mem_rotated_copy w _ _ z (rot_even_pcopy w hw hph i hi)
  have hcentral : x ∈ evenQCopy w 1 → x + v ∈ evenQCopy w 2 := by
    intro h
    have hoff :
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 1 0 + v =
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 2 0 := by
      have hb : (phase w == 1) = false := by simpa using hph
      ext <;> simp [AltPieces.evenQOffs, AltRotStep.offQ0, AltRotStep.shQ,
        SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts,
        v, latV, AltItem4.latV1, AltItem4.fracOf, SiteInduction.curE, Parents.current,
        Parents.combine, texV1Odd, texV1Even, texV2, hb] <;> ring
    unfold evenQCopy at h ⊢
    rw [mem_shift] at h ⊢
    have he : (x + v) -
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 2 0 =
        x - (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 1 0 := by
      rw [← hoff]
      abel
    simpa only [he] using h
  rcases hc with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · have h := (hq 1 (by omega) x).1 hc
    exact Or.inl ⟨h, hcentral h⟩
  · exact Or.inr (Or.inr ⟨(hp 1 (by omega) x).1 hc1, (hq 3 (by omega) (x + v)).1 hc2⟩)
  · exact Or.inr (Or.inl ⟨(hq 0 (by omega) x).1 hc1, (hp 0 (by omega) (x + v)).1 hc2⟩)

private def qRotateIndexOdd : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | _ => 0

/-- In the odd-first phase, rotation identifies the four individual doubled copies. -/
private theorem rot_odd_first_qcopy (w : Word) (hw : ¬ IsBase w) (hph : phase w = 1)
    (i : ℕ) (hi : i < 4) :
    shift (Standard.rot (evenQCopy w i)) (AltRotStep.tauE w) =
      oddPCopy (swapW w) (qRotateIndexOdd i) := by
  have h2 : ¬ ∀ d ∈ w, d = Digit.two := fun h => hw (Or.inr (Or.inr h))
  have hr := ((Standard.good_and_rot w).2.2).resolve_left h2
  have hp := (parentsAt_valid w).odd_parity
  have hq := (parentsAt_valid w).even_parity
  have heven : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  have hb : (phase w == 1) = true := by simp [hph]
  unfold evenQCopy oddPCopy
  rw [Standard.rot_shift, hr, Standard.shift_shift, Standard.shift_shift]
  congr 1
  interval_cases i <;>
    simp [AltPieces.evenQOffs, AltPieces.oddPOffs, qRotateIndexOdd, Standard.parentsAt_swapW, Parents.rotate,
      Standard.phase_swapW, hb, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq,
      AltRotStep.tauE, AltRotStep.tauEven, AltRotStep.tauShort, AltRotStep.offQ0,
      AltRotStep.offP0, AltRotStep.shQ, AltRotStep.shP, SurgicalAlt.coeffOff,
      SurgicalAlt.altQ0Coeff, SurgicalAlt.altP0Coeff, SurgicalDict.altShifts,
      Standard.tF, Standard.tV, texV1Odd, texV1Even, texV2, mulI] <;>
    (try constructor) <;> omega

/-- In the odd-first phase, rotation preserves the signs of the plain copies. -/
private theorem rot_odd_first_pcopy (w : Word) (hw : ¬ IsBase w) (hph : phase w = 1)
    (i : ℕ) (hi : i < 2) :
    shift (Standard.rot (evenPCopy w i)) (AltRotStep.tauE w) = oddQCopy (swapW w) i := by
  have h3 : ¬ ∀ d ∈ w, d = Digit.three := fun h => hw (Or.inr (Or.inl h))
  have hr := ((Standard.good_and_rot w).2.1).resolve_left h3
  have hp := (parentsAt_valid w).odd_parity
  have hq := (parentsAt_valid w).even_parity
  have heven : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 := hq
  have hb : (phase w == 1) = true := by simp [hph]
  unfold evenPCopy oddQCopy
  rw [Standard.rot_shift, hr, Standard.shift_shift, Standard.shift_shift]
  congr 1
  interval_cases i <;>
    simp [AltPieces.evenPOffs, AltPieces.oddQOffs, Standard.parentsAt_swapW, Parents.rotate,
      Standard.phase_swapW, hb, Fraction.rotate_of_odd hp, Fraction.rotate_of_even hq,
      AltRotStep.tauE, AltRotStep.tauEven, AltRotStep.tauShort, AltRotStep.offQ0,
      AltRotStep.offP0, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      SurgicalAlt.altP0Coeff, Standard.tF, Standard.tV, texV1Odd, texV1Even, texV2, mulI] <;>
    (try constructor) <;> omega

/-- The central doubled pair and two mixed seams cover the odd-first first-vector overlap. -/
theorem classify_first_odd (u : Word) (hw : ¬ IsBase (u ++ [Digit.three]))
    (hph : phase (u ++ [Digit.three]) = 1) (x : Site)
    (hx : x ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hxv : x + latV (u ++ [Digit.three]) true 1 0 ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let v := latV w true 1 0
    (x ∈ evenQCopy w 2 ∧ x + v ∈ evenQCopy w 1) ∨
      (x ∈ evenPCopy w 0 ∧ x + v ∈ evenQCopy w 0) ∨
      (x ∈ evenQCopy w 3 ∧ x + v ∈ evenPCopy w 1) := by
  let w := u ++ [Digit.three]
  let v := latV w true 1 0
  have hc := classify_first_rotated u hw x hx hxv
  change toOddFrame w x ∈ oddPCopy (swapW w) 0 ∨
      (toOddFrame w x ∈ oddQCopy (swapW w) 0 ∧
        toOddFrame w x + latV (swapW w) false 0 1 ∈ oddPCopy (swapW w) 2) ∨
      (toOddFrame w x ∈ oddPCopy (swapW w) 1 ∧
        toOddFrame w x + latV (swapW w) false 0 1 ∈ oddQCopy (swapW w) 1) at hc
  simp only [← toOddFrame_first] at hc
  have hq (i : ℕ) (hi : i < 4) (z : Site) :
      toOddFrame w z ∈ oddPCopy (swapW w) (qRotateIndexOdd i) ↔ z ∈ evenQCopy w i :=
    mem_rotated_copy w _ _ z (rot_odd_first_qcopy w hw hph i hi)
  have hp (i : ℕ) (hi : i < 2) (z : Site) :
      toOddFrame w z ∈ oddQCopy (swapW w) i ↔ z ∈ evenPCopy w i :=
    mem_rotated_copy w _ _ z (rot_odd_first_pcopy w hw hph i hi)
  have hcentral : x ∈ evenQCopy w 2 → x + v ∈ evenQCopy w 1 := by
    intro h
    have hoff :
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 2 0 + v =
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 1 0 := by
      have hb : (phase w == 1) = true := by simpa [w] using hph
      ext <;> simp [AltPieces.evenQOffs, AltRotStep.offQ0, AltRotStep.shQ,
        SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts,
        v, latV, AltItem4.latV1, AltItem4.fracOf, SiteInduction.curE, Parents.current,
        Parents.combine, texV1Odd, texV1Even, texV2, hb] <;> ring
    unfold evenQCopy at h ⊢
    rw [mem_shift] at h ⊢
    have he : (x + v) -
        (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 1 0 =
        x - (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 2 0 := by
      rw [← hoff]
      abel
    simpa only [he] using h
  rcases hc with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · have h := (hq 2 (by omega) x).1 hc
    exact Or.inl ⟨h, hcentral h⟩
  · exact Or.inr (Or.inl ⟨(hp 0 (by omega) x).1 hc1, (hq 0 (by omega) (x + v)).1 hc2⟩)
  · exact Or.inr (Or.inr ⟨(hq 3 (by omega) x).1 hc1, (hp 1 (by omega) (x + v)).1 hc2⟩)

/-- The two required vertical sides of the even register at a final three. -/
def evenRegisterVerticalMinus (u : Word) : List Site :=
  placedSites (vRevStringAt (SiteStrings.vWordOf u true).reverse 0)

def evenRegisterVerticalPlus (u : Word) : List Site :=
  placedSites (vStringAt (SiteStrings.vWordOf u true)
    (lastPosOf (hStringAt (SiteStrings.hWordOf u true) 0)))

/-- Exact side-containment obligation for the two noncentral mixed seams in each phase. -/
def FirstVectorMixedSideGeometry (u : Word) : Prop :=
  let w := u ++ [Digit.three]
  let v := latV w true 1 0
  let qoff := AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
  ¬ IsBase w →
    ((phase w ≠ 1 → ∀ x : Site, x ∉ evenQCopy w 1 →
      ((x ∈ evenQCopy w 0 → x + v ∈ evenPCopy w 0 →
          x - qoff.getD 0 0 ∈ evenRegisterVerticalMinus u) ∧
       (x ∈ evenPCopy w 1 → x + v ∈ evenQCopy w 3 →
          x + v - qoff.getD 3 0 ∈ evenRegisterVerticalPlus u))) ∧
     (phase w = 1 → ∀ x : Site, x ∉ evenQCopy w 2 →
      ((x ∈ evenPCopy w 0 → x + v ∈ evenQCopy w 0 →
          x + v - qoff.getD 0 0 ∈ evenRegisterVerticalPlus u) ∧
       (x ∈ evenQCopy w 3 → x + v ∈ evenPCopy w 1 →
          x - qoff.getD 3 0 ∈ evenRegisterVerticalMinus u))))

/-- A point in the left period overlap is on the reversed vertical side. -/
private theorem even_period_left (u : Word) (z : Site) (hz : z ∈ Standard.evenTile u)
    (hzU : z + texV1Even (StandardClause.fracEven u) ∈ Standard.evenTile u) :
    z ∈ evenRegisterVerticalMinus u := by
  let U := texV1Even (StandardClause.fracEven u)
  have h := AltItem4.stacked_v u true (z + U)
    (by simpa [SiteStrings.tileOf, U] using hzU)
    (by simpa [SiteStrings.tileOf, AltItem4.latV1, AltItem4.fracOf,
      SiteInduction.curE, StandardClause.fracEven, U] using hz)
  have hc := (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).2 h.2
  change z + U ∈ placedSites (vRevStringAt (SiteStrings.vWordOf u true).reverse U) at hc
  have hs := vRevStringAt_add (SiteStrings.vWordOf u true).reverse 0 U
  simp only [zero_add] at hs
  rw [hs, AltItem3.mem_placedSites_map, add_sub_cancel_right] at hc
  exact hc

/-- A point in the right period overlap is on the forward vertical side. -/
private theorem even_period_right (u : Word) (z : Site) (hz : z ∈ Standard.evenTile u)
    (hzU : z - texV1Even (StandardClause.fracEven u) ∈ Standard.evenTile u) :
    z ∈ evenRegisterVerticalPlus u := by
  have h := AltItem4.stacked_v u true z
    (by simpa [SiteStrings.tileOf] using hz)
    (by simpa [SiteStrings.tileOf, AltItem4.latV1, AltItem4.fracOf,
      SiteInduction.curE, StandardClause.fracEven] using hzU)
  exact (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers _ _).2 h.1

/-- Half-turns give the parent-period facts at the opposite mixed seam. -/
private theorem mixed_parent_opposite_periods (w : Word) (hw : ¬ IsBase w) (t : Site) :
    let P := (stateAt w).tOdd
    let Q := (stateAt w).tEven
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    ((phase w ≠ 1) → t ∈ Q → t + B - V - U ∈ P → t - U ∈ Q) ∧
      ((phase w = 1) → t ∈ Q → t + A + B - V ∈ P → t + U ∈ Q) := by
  let P := (stateAt w).tOdd
  let Q := (stateAt w).tEven
  let A := texV1Odd (parentsAt w).odd
  let B := texV2 (parentsAt w).odd
  let U := texV1Even (parentsAt w).even
  let V := texV2 (parentsAt w).even
  let CP := AltItem4.stdCentre (parentsAt w).odd
  let CQ := AltItem4.stdCentre (parentsAt w).even
  obtain ⟨-, -, hmp, hmq⟩ := AltItem5.parent_hyps hw
  have hCP : CP = A + B + (1, -1) := by
    ext <;> simp [CP, A, B, AltItem4.stdCentre, hmp, texV1Odd, texV2] <;> ring
  have hCQ : CQ = U + V + (1, -1) := by
    ext <;> simp [CQ, U, V, AltItem4.stdCentre, hmq, texV1Even, texV2]
    all_goals ring
  have pRef (z : Site) (hz : z ∈ P) : CP - z ∈ P := by
    have h := AltItem4.pcopy_refl hw CP 0 z (by simpa [P, Standard.shift] using hz)
    simpa [P, Standard.shift] using h
  have qRef (z : Site) (hz : z ∈ Q) : CQ - z ∈ Q := by
    have h := AltItem4.qcopy_refl hw CQ 0 z (by simpa [Q, Standard.shift] using hz)
    simpa [Q, Standard.shift] using h
  change ((phase w ≠ 1) → t ∈ Q → t + B - V - U ∈ P → t - U ∈ Q) ∧
    ((phase w = 1) → t ∈ Q → t + A + B - V ∈ P → t + U ∈ Q)
  constructor
  · intro hph ht htp
    have hP : CQ - t + A ∈ P := by
      have h := pRef (t + B - V - U) htp
      convert h using 1; rw [hCP, hCQ]; ext <;> simp <;> ring
    have h := (WeakAltMixedSeams.mixed_parent_periods w hw (CQ - t)).1 hph (qRef t ht) hP
    have h' := qRef (CQ - t + U) h.2
    convert h' using 1; ext <;> simp <;> ring
  · intro hph ht htp
    have hP : CQ - t - U ∈ P := by
      have h := pRef (t + A + B - V) htp
      convert h using 1; rw [hCP, hCQ]; ext <;> simp <;> ring
    have hQ : (CQ - t - U) + U ∈ Q := by
      convert qRef t ht using 1; ext <;> simp
    have h := (WeakAltMixedSeams.mixed_parent_periods w hw (CQ - t - U)).2 hph hP hQ
    have h' := qRef (CQ - t - U) h.1
    convert h' using 1; ext <;> simp <;> ring

/-- Copy offsets and the first vector in the even-first phase. -/
private theorem offsets_even_first (w : Word) (hph : phase w ≠ 1) :
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    let qo := AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
    let po := AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
    qo.getD 0 0 = 0 ∧ qo.getD 3 0 = A + B + B - U ∧
      po.getD 0 0 = U ∧ po.getD 1 0 = B + V - U ∧ latV w true 1 0 = A + U := by
  have hb : (phase w == 1) = false := by simpa using hph
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [AltPieces.evenQOffs, AltPieces.evenPOffs, AltRotStep.offQ0,
      AltRotStep.shQ, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts,
      latV, AltItem4.latV1, AltItem4.fracOf, SiteInduction.curE, Parents.current,
      Parents.combine, texV1Odd, texV1Even, texV2, hb] <;> ring

/-- Copy offsets and the first vector in the odd-first phase. -/
private theorem offsets_odd_first (w : Word) (hph : phase w = 1) :
    let A := texV1Odd (parentsAt w).odd
    let B := texV2 (parentsAt w).odd
    let U := texV1Even (parentsAt w).even
    let V := texV2 (parentsAt w).even
    let qo := AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
    let po := AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
    qo.getD 0 0 = A ∧ qo.getD 3 0 = U + B + B ∧
      po.getD 0 0 = 0 ∧ po.getD 1 0 = B + V + U + U ∧ latV w true 1 0 = A + U := by
  have hb : (phase w == 1) = true := by simp [hph]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [AltPieces.evenQOffs, AltPieces.evenPOffs, AltRotStep.offQ0,
      AltRotStep.shQ, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts,
      latV, AltItem4.latV1, AltItem4.fracOf, SiteInduction.curE, Parents.current,
      Parents.combine, texV1Odd, texV1Even, texV2, hb] <;> ring

/-- The four mixed-seam side containments, including points in the central copy. -/
def FirstVectorMixedSideGeometryFull (u : Word) : Prop :=
  let w := u ++ [Digit.three]
  let v := latV w true 1 0
  let qoff := AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
  ¬ IsBase w →
    ((phase w ≠ 1 → ∀ x : Site,
      ((x ∈ evenQCopy w 0 → x + v ∈ evenPCopy w 0 →
          x - qoff.getD 0 0 ∈ evenRegisterVerticalMinus u) ∧
       (x ∈ evenPCopy w 1 → x + v ∈ evenQCopy w 3 →
          x + v - qoff.getD 3 0 ∈ evenRegisterVerticalPlus u))) ∧
     (phase w = 1 → ∀ x : Site,
      ((x ∈ evenPCopy w 0 → x + v ∈ evenQCopy w 0 →
          x + v - qoff.getD 0 0 ∈ evenRegisterVerticalPlus u) ∧
       (x ∈ evenQCopy w 3 → x + v ∈ evenPCopy w 1 →
          x - qoff.getD 3 0 ∈ evenRegisterVerticalMinus u))))

/-- The two mixed seams use the required vertical sides of the actual even register. -/
theorem firstVectorMixedSideGeometryFull (u : Word) : FirstVectorMixedSideGeometryFull u := by
  let w := u ++ [Digit.three]
  let A := texV1Odd (parentsAt w).odd
  let B := texV2 (parentsAt w).odd
  let U := texV1Even (parentsAt w).even
  let V := texV2 (parentsAt w).even
  let qo := AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
  let po := AltPieces.evenPOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even
  let v := latV w true 1 0
  have hQ : (stateAt w).tEven = Standard.evenTile u := Standard.tEven_snoc_three u
  have hU : U = texV1Even (StandardClause.fracEven u) := by
    dsimp [U, w, StandardClause.fracEven]
    rw [parentsAt_append_singleton]
    rfl
  change ¬ IsBase w →
    ((phase w ≠ 1 → ∀ x : Site,
      ((x ∈ evenQCopy w 0 → x + v ∈ evenPCopy w 0 →
          x - qo.getD 0 0 ∈ evenRegisterVerticalMinus u) ∧
       (x ∈ evenPCopy w 1 → x + v ∈ evenQCopy w 3 →
          x + v - qo.getD 3 0 ∈ evenRegisterVerticalPlus u))) ∧
     (phase w = 1 → ∀ x : Site,
      ((x ∈ evenPCopy w 0 → x + v ∈ evenQCopy w 0 →
          x + v - qo.getD 0 0 ∈ evenRegisterVerticalPlus u) ∧
       (x ∈ evenQCopy w 3 → x + v ∈ evenPCopy w 1 →
          x - qo.getD 3 0 ∈ evenRegisterVerticalMinus u))))
  intro hw
  constructor
  · intro hph x
    obtain ⟨hq0, hq3, hp0, hp1, hv⟩ := offsets_even_first w hph
    change qo.getD 0 0 = 0 at hq0
    change qo.getD 3 0 = A + B + B - U at hq3
    change po.getD 0 0 = U at hp0
    change po.getD 1 0 = B + V - U at hp1
    change v = A + U at hv
    constructor
    · intro hq hp
      have hq' : x ∈ (stateAt w).tEven := by
        change x ∈ shift (stateAt w).tEven (qo.getD 0 0) at hq
        rw [mem_shift] at hq
        simpa only [hq0, sub_zero] using hq
      have hp' : x + A ∈ (stateAt w).tOdd := by
        change x + v ∈ shift (stateAt w).tOdd (po.getD 0 0) at hp
        rw [mem_shift] at hp
        have he : (x + v) - po.getD 0 0 = x + A := by rw [hp0, hv]; abel
        simpa only [he] using hp
      have hm := (WeakAltMixedSeams.mixed_parent_periods w hw x).1 hph hq' hp'
      have hs := even_period_left u x (by simpa [hQ] using hq') (by simpa only [hQ, ← hU] using hm.2)
      simpa only [hq0, sub_zero] using hs
    · intro hp hq
      let t := x + v - qo.getD 3 0
      have hq' : t ∈ (stateAt w).tEven := by
        change x + v ∈ shift (stateAt w).tEven (qo.getD 3 0) at hq
        rw [mem_shift] at hq
        exact hq
      have hp' : t + B - V - U ∈ (stateAt w).tOdd := by
        change x ∈ shift (stateAt w).tOdd (po.getD 1 0) at hp
        rw [mem_shift] at hp
        have he : t + B - V - U = x - po.getD 1 0 := by
          dsimp [t]; rw [hq3, hp1, hv]; abel
        simpa only [he] using hp
      have hm := (mixed_parent_opposite_periods w hw t).1 hph hq' hp'
      exact even_period_right u t (by simpa [hQ] using hq') (by simpa only [hQ, ← hU] using hm)
  · intro hph x
    obtain ⟨hq0, hq3, hp0, hp1, hv⟩ := offsets_odd_first w hph
    change qo.getD 0 0 = A at hq0
    change qo.getD 3 0 = U + B + B at hq3
    change po.getD 0 0 = 0 at hp0
    change po.getD 1 0 = B + V + U + U at hp1
    change v = A + U at hv
    constructor
    · intro hp hq
      let t := x + v - qo.getD 0 0
      have hp' : x ∈ (stateAt w).tOdd := by
        change x ∈ shift (stateAt w).tOdd (po.getD 0 0) at hp
        rw [mem_shift] at hp
        simpa only [hp0, sub_zero] using hp
      have hq' : x + U ∈ (stateAt w).tEven := by
        change x + v ∈ shift (stateAt w).tEven (qo.getD 0 0) at hq
        rw [mem_shift] at hq
        have hqt : t ∈ (stateAt w).tEven := hq
        have he : t = x + U := by dsimp [t]; rw [hq0, hv]; abel
        rw [he] at hqt
        exact hqt
      have hm := (WeakAltMixedSeams.mixed_parent_periods w hw x).2 hph hp' hq'
      have hQ' : t ∈ (stateAt w).tEven := by
        have he : t = x + U := by dsimp [t]; rw [hq0, hv]; abel
        simpa only [he] using hq'
      have hQ'' : t - U ∈ (stateAt w).tEven := by
        have he : t - U = x := by dsimp [t]; rw [hq0, hv]; abel
        simpa only [he] using hm.1
      exact even_period_right u t (by simpa [hQ] using hQ') (by simpa only [hQ, ← hU] using hQ'')
    · intro hq hp
      let t := x - qo.getD 3 0
      have hq' : t ∈ (stateAt w).tEven := by
        change x ∈ shift (stateAt w).tEven (qo.getD 3 0) at hq
        rw [mem_shift] at hq
        exact hq
      have hp' : t + A + B - V ∈ (stateAt w).tOdd := by
        change x + v ∈ shift (stateAt w).tOdd (po.getD 1 0) at hp
        rw [mem_shift] at hp
        have he : t + A + B - V = (x + v) - po.getD 1 0 := by
          dsimp [t]; rw [hq3, hp1, hv]; abel
        simpa only [he] using hp
      have hm := (mixed_parent_opposite_periods w hw t).2 hph hq' hp'
      exact even_period_left u t (by simpa [hQ] using hq') (by simpa only [hQ, ← hU] using hm)


/-- The noncentral mixed-side formulation follows from the full seam containments. -/
theorem firstVectorMixedSideGeometry (u : Word) : FirstVectorMixedSideGeometry u := by
  intro hw
  obtain ⟨he, ho⟩ := firstVectorMixedSideGeometryFull u hw
  exact ⟨fun hph x _ => he hph x, fun hph x _ => ho hph x⟩

end FLatticePaper.Tiles.WeakAltFirstVectorGeometry
