import FLatticePaper.Tiles.TileCompatRotation
import FLatticePaper.Tiles.AltItem4Defs

/-! The seventh entry of an alternate child at an exit from a base word. -/

namespace FLatticePaper.Tiles.AltParentNear

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalWeak SurgicalAlt SurgicalDict JointFamily JointInduction JointGlue TileCompatInputs BaseTileProps

private def head (d x y : ℤ) := min (d-y-1) 0 + min (2*d-1-y) 0 + max (y-x-d+1) 0 +
  if (-1 ≤ x ∧ x ≤ 0 ∧ y = 2*d) ∨ (d ≤ x ∧ x ≤ d+1 ∧ y = d-2) ∨ (y-x = d-1 ∧ 0 < x ∧ x < d) then 1 else 0
private def stair (d x y : ℤ) := min (d-y) 0 + if (x=0 ∧ y=d+1) ∨ (x=d+1 ∧ y=d-1) then 1 else 0
private def ladder (d x y : ℤ) := min 0 (d-y) + min 0 (2*d-y) + max (y-x-d) 0 +
  if (x= -1 ∧ y=2*d+1) ∨ (x=d+1 ∧ y=d-1) ∨ (y-x=d ∧ 0<x ∧ x<d) then 1 else 0
private def tile (lad : Bool) (d : ℤ) := if lad then nladderF (d-1) else nstairF d
private noncomputable def value (lad : Bool) (d : ℤ) := if lad then paperNearLadderValue (d-1) else paperNearStairValue d
private def term (lad : Bool) (d : ℤ) := if lad then ladder (d-1) else stair d

private def row (d : ℤ) (lad : Bool) (h a : Site) (s c : ℤ) : Prop :=
  h.2-h.1 = 2*s ∧ ∀ x y, (x,y) ∈ paperNearStairAltTile d → (x+h.1,y+h.2) ∈ tile lad d →
    term lad d (x+h.1) (y+h.2)-head d x y = (a.1-s)*x + (a.2+s)*y + c

private theorem value_eq (lad : Bool) (d x y : ℤ) :
    value lad d (x,y) = -((y-x)^2/4) + term lad d x y := by
  cases lad
  · change paperNearStairValue d (x,y) = _ + stair d x y
    rw [pnsV]
    simp only [stair, Prod.mk.injEq, add_assoc]
  · change paperNearLadderValue (d-1) (x,y) = _ + ladder (d-1) x y
    rw [pnlV]
    simp only [ladder, Prod.mk.injEq, add_assoc]

private theorem difference (d : ℤ) (lad : Bool) (h a : Site) (s c : ℤ) (r : row d lad h a s c)
    (z : Site) (hz : z ∈ paperNearStairAltTile d) (ht : z+h ∈ tile lad d) :
    value lad d (z+h) - paperNearStairAltValue d z = dotS a z + c - s^2 := by
  obtain ⟨x,y⟩ := z
  have hzv : value lad d ((x,y)+h) = -(((y+h.2)-(x+h.1))^2/4)+term lad d (x+h.1) (y+h.2) :=
    value_eq lad d (x+h.1) (y+h.2)
  have hh : paperNearStairAltValue d (x,y) = -((y-x)^2/4)+head d x y := by
    rw [pnsA]
    simp only [head, add_assoc]
  have he := sq4_sym (-s) (y-x)
  have e : (2*(-s)-(y-x))^2 = ((y+h.2)-(x+h.1))^2 := by
    have h' : 2*(-s)-(y-x) = -((y+h.2)-(x+h.1)) := by linarith only [r.1]
    rw [h',neg_sq]
  rw [e] at he
  rw [hzv,hh]
  dsimp only [dotS]
  linear_combination r.2 x y hz ht - he

private abbrev den (j : ℤ) := 2*j+3
private abbrev slope (j : ℤ) : Site := (j+1,-(j+2))

set_option maxHeartbeats 400000 in
private theorem plus_row (j : ℤ) (hj : 1 ≤ j) : row (den j) true (-2,den j-1) (slope j) (j+2) 2 := by
  constructor
  · dsimp [den]; ring
  intro x y hx hy
  rw [mem_nsAlt] at hx
  change (x-2,y+(den j-1)) ∈ nladderF (den j-1) at hy
  rw [mem_nladderF_ab _ (by dsimp [den]; omega)] at hy
  simp only [den] at hx hy
  simp only [term,if_true,ladder,head,den,min_def,max_def]
  ring_nf
  grind

private theorem minus_row (j : ℤ) (hj : 1 ≤ j) : row (den j) true (den j,den j-2) 0 (-1) 1 := by
  constructor
  · dsimp; ring
  intro x y hx hy
  rw [mem_nsAlt] at hx
  change (x+den j,y+(den j-2)) ∈ nladderF (den j-1) at hy
  rw [mem_nladderF_ab _ (by dsimp [den]; omega)] at hy
  have loc : (x=0 ∧ 1≤y ∧ y≤den j-2) ∨ (x= -1 ∧ den j+1≤y ∧ y≤2*den j-2) := by
    dsimp [den] at *; omega
  clear hx hy
  simp only [term,if_true,ladder,head,den,Prod.fst_zero,Prod.snd_zero,min_def,max_def] at loc ⊢
  ring_nf
  grind

private theorem plain_row (j : ℤ) (hj : 1 ≤ j) : row (den j) false (den j-1,2*den j-2) (slope j) (j+1) (2-den j) := by
  constructor
  · dsimp [den]; ring
  intro x y hx hy
  rw [mem_nsAlt] at hx
  change (x+(den j-1),y+(2*den j-2)) ∈ nstairF (den j) at hy
  rw [mem_nstairF_ab _ (by dsimp [den]; omega)] at hy
  have loc : 0≤x ∧ x≤2 ∧ y=1 := by dsimp [den] at *; omega
  clear hx hy
  simp only [term,Bool.false_eq_true,if_false,stair,head,den,min_def,max_def]
  ring_nf
  grind

private def headSpec (H : PartialOdometer) (d : ℤ) := ∀ z ∈ H.dom,
  z+(0,1) ∈ paperNearStairAltTile d ∧ H.val z = paperNearStairAltValue d (z+(0,1))
private def tileSpec (T : PartialOdometer) (lad : Bool) (d : ℤ) := ∀ z ∈ T.dom,
  z+(0,1) ∈ tile lad d ∧ T.val z = value lad d (z+(0,1))

private theorem place_row {ps : List Piece} {i : ℕ} {H T : PartialOdometer} {b t a u h g : Site}
    {d s c : ℤ} {lad : Bool} (hi : ps[6]? = some (stdPiece H b a)) (hj : ps[i]? = some (stdPiece T t u))
    (hh : headSpec H d) (ht : tileSpec T lad d) (he : b-t = h) (ha : a-u = g) (r : row d lad h g s c) :
    PairCompat ps 6 i := by
  intro p q ep eq
  rw [hi,Option.some.injEq] at ep
  rw [hj,Option.some.injEq] at eq
  subst p; subst q
  refine ⟨dotS g (b-(0,1))-c+s^2, fun x xp xq _ _ => ?_⟩
  obtain ⟨hm,hv⟩ := hh _ (mem_shift.mp (show x ∈ shift H.dom b from xp))
  obtain ⟨tm,tv⟩ := ht _ (mem_shift.mp (show x ∈ shift T.dom t from xq))
  have pos : x-b+(0,1)+h = x-t+(0,1) := by rw [←he]; abel
  have vd := difference _ _ _ _ _ _ r _ hm (by rw [pos]; exact tm)
  rw [pos,←ha] at vd
  change H.val (x-b)+dotS a x-(T.val (x-t)+dotS u x) = _
  rw [hv,tv,←ha]
  simp only [dotS,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at vd ⊢
  linear_combination -vd

private abbrev regT (D : JointData) (f : Word → JSlice) (w : Word) :=
  regOdo D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
private abbrev regH (D : JointData) (f : Word → JSlice) (w : Word) :=
  regOdo D.S (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (regsAt w).1 true
private abbrev pieces (D : JointData) (f : Word → JSlice) (w : Word) :=
  tileAltEvenPieces D.S (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven)
    (fun u => (below f w u).aOdd) (fun u => (below f w u).aEven) (fun u => (below f w u).lEven) w

private theorem representatives (D : JointData) (f : Word → JSlice) (w : Word) (j : ℤ) (hj : 1 ≤ j)
    (last : w.getLast? = some .one) (ph : W1Odd w = true)
    (p : (parentsAt w).odd = ⟨j+1,j+2⟩) (q : (parentsAt w).even = ⟨2*j+1,2*j+3⟩)
    (H : headSpec (regH D f w) (den j)) (P : tileSpec (regT D f w (regsAt w).1 true) false (den j))
    (Q : tileSpec (regT D f w (regsAt w).2 false) true (den j)) :
    ∀ i ∈ [0,2,4], PairCompat (pieces D f w) 6 i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have geometry : ∀ {a b : Site}, a.1 = b.1 → a.2 = b.2 → a = b := fun hx hy => Prod.ext hx hy
  rcases hi with rfl | rfl | rfl
  all_goals simp only [pieces, tileAltEvenPieces, altTypeOf, last, ph,
    Option.bind_some, altP1Coeff, ↓reduceIte]
  case' inl => apply place_row rfl rfl H Q ?_ ?_ (plus_row j hj)
  case' inr.inl => apply place_row rfl rfl H Q ?_ ?_ (minus_row j hj)
  case' inr.inr => apply place_row rfl rfl H P ?_ ?_ (plain_row j hj)
  all_goals apply geometry <;> simp [altOff, altAff, altQ0Coeff, coeffOff, coeffAffine, vP1, vP2, vQ1, vQ2,
    texV1Odd, texV1Even, texV2, den, p, q] <;> ring

/-- At a one exit from a positive run of twos, the odd alternate register agrees up to
a constant with each of the six standard entries of the even alternate child. -/
theorem even_after_twos (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = PaperAltBaseCond)
    (f : Word → JSlice) (j : ℕ) (hj : 1 ≤ j) :
    let w := List.replicate j Digit.two ++ [.one]
    GoodBelow D f w.length → ∀ i < 6, PairCompat (pieces D f w) 6 i := by
  let v := List.replicate j Digit.two
  let w := v ++ [Digit.one]
  change GoodBelow D f w.length → _
  intro hg
  have lt : v.length < w.length := by simp [w]
  have hv : IsBase v := AltRotStep.isBase_replicate_two j
  have hn : ¬IsBase w := AltItem4.not_base_snoc_one v
  obtain ⟨eo,ee,ao,ae⟩ := (hg v lt).1.2.2.1.1 hv
  have hs := (hg v lt).1.1.2.2.1 hv
  have ha := (hg v lt).1.2.1.2.2.1 hv
  rw [hS] at hs
  rw [hA] at ha
  have st : PaperBaseCond v (f v).tOdd (f v).tEven := by rwa [eo,ee]
  have al : PaperAltBaseCond v (f v).aOdd (f v).aEven := by rwa [ao,ae]
  obtain ⟨dp,vp,dq,vq⟩ := st.2.2 j hj rfl
  obtain ⟨dh,vh,-⟩ := al.2.2 j hj rfl
  have regs : regsAt w = (some v, some v) := by simp [w, WeakStepPaper.regsAt_snoc, regStep]
  have H : headSpec (f v).aOdd (den j) := fun z hz => ⟨(dh z).1 hz,vh z hz⟩
  have P : tileSpec (f v).tOdd false (den j) := by
    rintro ⟨x,y⟩ hz
    refine ⟨?_, vp _ hz⟩
    change (x+0,y+1) ∈ nstairF _
    simpa only [add_zero] using (mem_nstairN_ab _ x y).1 (dp ▸ hz)
  have Q : tileSpec (f v).tEven true (den j) := by
    have length_eq : den j - 1 = 2*(j : ℤ)+2 := by dsimp [den]; ring
    rintro ⟨x,y⟩ hz
    change (x+0,y+1) ∈ nladderF (den j-1) ∧ _ = paperNearLadderValue (den j-1) _
    rw [length_eq]
    exact ⟨by simpa only [add_zero] using (mem_nladderN_ab _ x y).1 (dq ▸ hz), vq _ hz⟩
  apply (AltParentReflection.three_representatives D hS hA f w hg hn).2
  apply representatives D f w j (by exact_mod_cast hj) (by simp [w])
  · simp [w,v,W1Odd,phase,List.count_replicate]
  · simpa only [w,parentsAt_append_singleton,Parents.step] using cur_odd_two j
  · simpa only [w,parentsAt_append_singleton,Parents.step] using cur_even_two j
  · simpa only [regH,regs,regOdo,JointRot.below_of_lt _ _ _ lt] using H
  · simpa only [regT,regs,regOdo,JointRot.below_of_lt _ _ _ lt] using P
  · simpa only [regT,regs,regOdo,JointRot.below_of_lt _ _ _ lt] using Q

end FLatticePaper.Tiles.AltParentNear
