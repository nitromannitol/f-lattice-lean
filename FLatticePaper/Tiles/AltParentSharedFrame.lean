import FLatticePaper.Tiles.CorrectedMixedPlacement

/-! The two standard grandparents shared by a translated alternate parent and a standard copy. -/

namespace FLatticePaper.Tiles.AltParentSharedFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open CorrectedEvenPlacement CorrectedDomainLattice CorrectedRegisterDiagram CorrectedRegisterWords
open CorrectedRegisterLattice CorrectedPlacementFrames CorrectedPlacedDiagram CorrectedWordCoverage

/-- The outer standard copy, the two polygons of the head, and the two common grandparents. -/
def block (one : Bool) (a b u v : Site) (prev : ℤ) (i : ℕ) : Block :=
  let e := orientation one prev
  let oldA := if one then u+u-a else a-u-u
  let oldB := if one then v-b else b-v
  let oldU := if one then a-u else u
  let oldV := if one then b+b-v else v
  let h := if e=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v)
  let sibling := if one then u else a-u
  match i with
  | 0 => if one then ⟨if e=1 then 0 else a,u,v,0,0⟩ else ⟨if e=1 then u else 0,a,b,0,0⟩
  | 1 => ⟨h,sibling,b,0,0⟩
  | 2 => ⟨h+oldB+prev • oldU,sibling,b,0,0⟩
  | 3 => ⟨h+(if prev=1 then oldU else 0),oldA,oldB,0,0⟩
  | _ => ⟨h+(if prev=1 then oldA+oldB+oldU-oldV else oldB-oldU-oldV),oldU,oldV,0,0⟩

def shape (one : Bool) (r : Register) (prev : ℤ) (i : ℕ) : Shape :=
  let e := orientation one prev
  let q := block one (r.M,0) (0,r.M) (r.T,e) (e,2*r.T) prev i
  ⟨q.c,q.a,q.b,0,0⟩

private theorem block_three (one : Bool) (a b u v : Site) (prev : ℤ) :
    block one a b u v prev 3 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if prev=1 then (if one then a-u else u) else 0),
        if one then u+u-a else a-u-u,if one then v-b else b-v,0,0⟩ := rfl

/-- A site in the outer intersection belongs to one of the common grandparents. -/
def Cover (P : ℕ → Prop) : Prop := P 0 → (P 1 ∨ P 2) → P 3 ∨ P 4

private theorem images (one : Bool) (p : Fraction) (g : Periods) (r : Register) (prev : ℤ)
    (F : Frame p r (orientation one prev) g 1) (i : Fin 5) :
    Projects p (block one g.a g.b g.u g.v prev i.val) (shape one r prev i.val) := by
  cases one <;> fin_cases i <;> constructor
  all_goals (dsimp [shape,block,-Prod.mk_add_mk,-Prod.mk_sub_mk,-Prod.smul_mk]; try simp only [Nat.cast_zero,zero_smul])
  all_goals repeat' first | exact F.a | exact F.b | exact F.u | exact F.v | exact Image.zero _
                          | apply Image.add | apply Image.sub | apply Image.smul | split

private theorem periods_mem (one : Bool) (i : Fin 5) : FromPeriods one (fun r e => shape one r e i.val) := by
  intro L r prev a b u v _ _
  cases one <;> fin_cases i <;> constructor
  all_goals dsimp [shape,block,-Prod.mk_add_mk,-Prod.mk_sub_mk,-Prod.smul_mk]
  all_goals repeat' first | assumption | exact L.zero_mem | apply L.add_mem | apply L.sub_mem
                          | apply L.zsmul_mem | split

set_option maxHeartbeats 400000 in
private theorem old_fits (r : Register) (c : Site) (W prev : ℤ) (par : Bool) (sec : Fin 3)
    (n : 1≤r.n) (d : r.n<r.d) (den : 3≤r.d) (size : 3*r.d+r.n≤W) (sg : prev=1 ∨ prev= -1) :
    let s : Shape := ⟨c,(W,-2*prev),(-prev,W),0,0⟩
    CorrectedRegisterFaces.Fits (s.probe r par sec) := by
  intro s
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec <;> constructor
  all_goals try (intro i; fin_cases i)
  all_goals (norm_num [s,Shape.probe,CorrectedRegisterFaces.low,CorrectedRegisterFaces.high,bias,
    displacement,mulI,Fin.ext_iff,Prod.smul_mk]; omega)

set_option maxHeartbeats 400000 in
theorem fits_at (c : Site) (one : Bool) (r : Register) (prev : ℤ) (sg : prev=1 ∨ prev= -1)
    (par : Bool) (sec : Fin 3) (reg : Regular r one sec) (i : Fin 5) :
    CorrectedRegisterFaces.Fits (({shape one r prev i.val with corner:=c} : Shape).probe r par sec) := by
  have H := reg.oddSize
  have E := reg.evenSize
  have n := reg.num
  have d := reg.den
  have wd := CorrectedRegisterWidths.register_widths reg
  have minDen : 3≤r.d := by
    have a := reg.oddX
    have b := reg.evenX
    cases one <;> norm_num [oldOdd,oldEven] at a b <;> omega
  by_cases old : i.val=3
  · let W := if one then 2*r.T-r.M else r.M-2*r.T
    have bound : 3*r.d+r.n ≤ W := by cases one <;> dsimp [W] at * <;> omega
    have eq : shape one r prev i.val = ⟨(shape one r prev i.val).corner,(W,-2*prev),(-prev,W),0,0⟩ := by
      rw [old]
      cases one
      all_goals
        simp only [shape,block_three,orientation,W,Bool.false_eq_true,↓reduceIte]
        congr 1 <;> apply Prod.ext <;> simp <;> ring
    rw [eq]
    exact old_fits r _ W prev par sec n (by omega) minDen bound sg
  · apply CorrectedRegisterWidths.fits _ _ n (by omega) _ par sec
    cases one <;> fin_cases i <;> rcases sg with rfl|rfl
    all_goals first | exact (old rfl).elim | constructor
    all_goals norm_num [shape,block,orientation] at H E wd ⊢ <;> omega

set_option maxHeartbeats 400000 in
theorem aligned (x : Digit) (xs : Word) (one : Bool) (prev : ℤ) (i : Fin 5) :
    let w := x::xs
    let g := periods (w++[exit one])
    let q := block one g.a g.b g.u g.v prev i.val
    CorrectedPhysicalFaces.Aligned q.a q.b (firstSector x) := by
  let P := parentsAt (x::xs)
  let s := firstSector x
  obtain ⟨hp,hq⟩ := sectors x xs
  change inSector s (texV1Odd P.odd) at hp
  change inSector s (texV1Even P.even) at hq
  obtain ⟨_,np,_⟩ := (parentsAt_valid (x::xs)).odd_bounds
  obtain ⟨_,nq,_⟩ := (parentsAt_valid (x::xs)).even_bounds
  change 0≤P.odd.num at np
  change 0≤P.even.num at nq
  intro w g q
  have pre := CorrectedMixedPlacement.stem_at_exit w one
  change CorrectedPhysicalFaces.Aligned
    (block one (vP1 (stemPrefix (w++[exit one]))) (vP2 (stemPrefix (w++[exit one])))
      (vQ1 (stemPrefix (w++[exit one]))) (vQ2 (stemPrefix (w++[exit one]))) prev i.val).a
    (block one (vP1 (stemPrefix (w++[exit one]))) (vP2 (stemPrefix (w++[exit one])))
      (vQ1 (stemPrefix (w++[exit one]))) (vQ2 (stemPrefix (w++[exit one]))) prev i.val).b s
  rw [pre]
  simp only [vP1,vP2,vQ1,vQ2,parentsAt_append_singleton]
  change CorrectedPhysicalFaces.Aligned
    (block one (texV1Odd (P.step (exit one)).odd) (texV2 (P.step (exit one)).odd)
      (texV1Even (P.step (exit one)).even) (texV2 (P.step (exit one)).even) prev i.val).a
    (block one (texV1Odd (P.step (exit one)).odd) (texV2 (P.step (exit one)).odd)
      (texV1Even (P.step (exit one)).even) (texV2 (P.step (exit one)).even) prev i.val).b s
  rcases (show s=0 ∨ s=1 ∨ s=2 by have := s.isLt; omega) with hs|hs|hs <;> cases one <;> fin_cases i
  all_goals (norm_num [hs,block,CorrectedPhysicalFaces.Aligned,inSector,exit,Parents.step,Parents.current,
    Parents.combine,texV1Odd,texV1Even,texV2,Fin.ext_iff] at hp hq ⊢; omega)

/-- The common physical frame, including the projected corner of each of the two grandparents. -/
theorem at_site (x : Digit) (xs : Word) (one : Bool) (nw : ¬ IsBase (x::xs)) (z : Site) :
    let w := x::xs
    let t := w++[exit one]
    let P := parentsAt w
    let prev := -P.odd.det P.even
    let p := P.current .odd
    let r := register P one 1 (chart p (representative z))
    let par := CorrectedCellsBands.oddSite z
    let sec := firstSector x
    let B := block one (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) prev
    Regular r one sec ∧ (prev=1 ∨ prev= -1) ∧ r.M ∣ r.S ∧
      (∀ i : Fin 5, (shape one r prev i.val).lattice r (orientation one prev) par sec) ∧
      (∀ i : Fin 5, (B i.val).mem z ↔ (shape one r prev i.val).contains r par sec) ∧
      (∀ i : Fin 5, Projects p (B i.val) (shape one r prev i.val)) := by
  intro w t P prev p r par sec B
  let g := periods t
  have reg : Regular r one sec := regular x xs nw one 1 (by decide) _
  have sign : prev=1 ∨ prev= -1 := by rcases (parentsAt_valid w).unit_det with h|h <;> simp [prev,P,h]
  have lat (i : Fin 5) := CorrectedRegisterLattice.from_periods w one par sec 1
    (representative z) (representative_even z) (fun R E => shape one R E i.val) (periods_mem one i)
  have pre := CorrectedMixedPlacement.stem_at_exit w one
  have F := CorrectedPlacementFrames.word t w one pre (chart p (representative z))
  dsimp only at F
  rw [show length t=1 from CorrectedMixedPlacement.run w one] at F
  have hm : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) reg.scale
  have test (i : Fin 5) : (block one g.a g.b g.u g.v prev i.val).mem z ↔ (shape one r prev i.val).contains r par sec :=
    (Projects.band_iff (r := r) z sec (images one p g r prev F i) (aligned x xs one prev i) hm rfl).trans
      (CorrectedRegisterFaces.shape_iff _ _ _ _ (fits_at (shape one r prev i.val).corner one r prev sign par sec reg i))
  have axes : g.a=vP1 t ∧ g.b=vP2 t ∧ g.u=vQ1 t ∧ g.v=vQ2 t := by simp [g,t,CorrectedEvenPlacement.periods,pre]
  refine ⟨reg,sign,dvd_mul_left r.M (1:ℤ),lat,?_,?_⟩
  · intro i
    simpa only [B,←axes.1,←axes.2.1,←axes.2.2.1,←axes.2.2.2] using test i
  · intro i
    simpa only [B,←axes.1,←axes.2.1,←axes.2.2.1,←axes.2.2.2] using images one p g r prev F i

/-- Transport the register inclusion to a site of the actual child. -/
theorem physical (x : Digit) (xs : Word) (one : Bool) (nw : ¬ IsBase (x::xs)) (z : Site)
    (arithmetic : ∀ (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3),
      Regular r one sec → (prev=1 ∨ prev= -1) → r.M ∣ r.S →
      (∀ i : Fin 5, (shape one r prev i.val).lattice r (orientation one prev) par sec) →
      Cover (fun i => (shape one r prev i).contains r par sec)) :
    let w := x::xs
    let t := w++[exit one]
    let prev := -(parentsAt w).odd.det (parentsAt w).even
    Cover (fun i => (block one (vP1 t) (vP2 t) (vQ1 t) (vQ2 t) prev i).mem z) := by
  intro w t prev
  obtain ⟨reg,sign,mult,lat,test,_⟩ := at_site x xs one nw z
  have ar := arithmetic _ _ _ _ reg sign mult lat
  intro s h
  exact (ar ((test 0).mp s) (h.imp (test 1).mp (test 2).mp)).imp (test 3).mpr (test 4).mpr

end FLatticePaper.Tiles.AltParentSharedFrame
