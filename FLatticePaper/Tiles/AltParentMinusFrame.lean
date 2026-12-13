import FLatticePaper.Tiles.AltParentSharedFrame
import Mathlib.Tactic.IntervalCases

/-! The two grandparents of the negative even copy and the adjacent standard period domains in Case 3. -/

namespace FLatticePaper.Tiles.AltParentMinusFrame

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard JointFamily
open CorrectedEvenPlacement CorrectedDomainLattice CorrectedRegisterDiagram CorrectedRegisterWords
open CorrectedRegisterLattice CorrectedPlacementFrames CorrectedPlacedDiagram CorrectedWordCoverage

/-- The direction vectors are those of four standard or alternate shapes already used in the comparison. -/
def directions (one : Bool) : ℕ → Fin 5
  | 0 => if one then 0 else 4
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 0

def corner (one : Bool) (a b u v : Site) (prev : ℤ) (i : ℕ) : Site :=
  let e := orientation one prev
  let oldA := if one then u+u-a else a-u-u
  let oldB := if one then v-b else b-v
  let oldU := if one then a-u else u
  let oldV := if one then b+b-v else v
  let h := (AltParentSharedFrame.block one a b u v prev 1).c
  let j := if one then h else h+(if prev=1 then oldB else oldB-oldU)
  match i with
  | 0 => if e=1 then a+b else b
  | 1 => h
  | 2 => h+oldB+prev • oldU
  | 3 => h+(if one then (if prev=1 then oldV else oldU+oldV)
                     else (if prev=1 then oldB+oldU+oldU else oldB-oldU))
  | 4 => h+(if one then (if prev=1 then 0 else oldA)
                     else (if prev=1 then oldA+oldB+oldB+oldU else oldB+oldB-oldU))
  | 5 => j
  | _ => j+(if one then -prev else prev) • (if one then u else a)

def block (one : Bool) (a b u v : Site) (prev : ℤ) (i : ℕ) : Block :=
  {AltParentSharedFrame.block one a b u v prev (directions one i).val with c:=corner one a b u v prev i}

def shape (one : Bool) (r : Register) (prev : ℤ) (i : ℕ) : Shape :=
  let e := orientation one prev
  {AltParentSharedFrame.shape one r prev (directions one i).val with
    corner:=corner one (r.M,0) (0,r.M) (r.T,e) (e,2*r.T) prev i}

theorem sblock0 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 0 = (if one then ⟨if orientation one prev=1 then 0 else a,u,v,0,0⟩
      else ⟨if orientation one prev=1 then u else 0,a,b,0,0⟩) := rfl
theorem sblock1 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 1 =
      ⟨if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v),
        if one then u else a-u,b,0,0⟩ := rfl
theorem sblock2 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 2 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if one then v-b else b-v)+prev • (if one then a-u else u),if one then u else a-u,b,0,0⟩ := rfl
theorem sblock3 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 3 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if prev=1 then (if one then a-u else u) else 0),if one then u+u-a else a-u-u,if one then v-b else b-v,0,0⟩ := rfl
theorem sblock4 (one : Bool) (a b u v : Site) (prev : ℤ) :
    AltParentSharedFrame.block one a b u v prev 4 =
      ⟨(if orientation one prev=1 then (if one then a+b-u else v) else (if one then b+u else u+u+v))+
        (if prev=1 then (if one then u+u-a else a-u-u)+(if one then v-b else b-v)+(if one then a-u else u)-
            (if one then b+b-v else v)
          else (if one then v-b else b-v)-(if one then a-u else u)-(if one then b+b-v else v)),
        if one then a-u else u,if one then b+b-v else v,0,0⟩ := rfl

theorem corner0 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 0 = (if orientation one prev=1 then a+b else b) := rfl
theorem corner1 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 1 = (AltParentSharedFrame.block one a b u v prev 1).c := rfl
theorem corner2 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 2 = (AltParentSharedFrame.block one a b u v prev 1).c+(if one then v-b else b-v)+prev • (if one then a-u else u) := rfl
theorem corner3 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 3 = (AltParentSharedFrame.block one a b u v prev 1).c+(if one then (if prev=1 then (if one then b+b-v else v) else (if one then a-u else u)+(if one then b+b-v else v))
      else (if prev=1 then (if one then v-b else b-v)+(if one then a-u else u)+(if one then a-u else u) else (if one then v-b else b-v)-(if one then a-u else u))) := rfl
theorem corner4 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 4 = (AltParentSharedFrame.block one a b u v prev 1).c+(if one then (if prev=1 then 0 else (if one then u+u-a else a-u-u))
      else (if prev=1 then (if one then u+u-a else a-u-u)+(if one then v-b else b-v)+(if one then v-b else b-v)+(if one then a-u else u) else (if one then v-b else b-v)+(if one then v-b else b-v)-(if one then a-u else u))) := rfl
theorem corner5 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 5 = (if one then (AltParentSharedFrame.block one a b u v prev 1).c else (AltParentSharedFrame.block one a b u v prev 1).c+(if prev=1 then (if one then v-b else b-v) else (if one then v-b else b-v)-(if one then a-u else u))) := rfl
theorem corner6 (one : Bool) (a b u v : Site) (prev : ℤ) :
    corner one a b u v prev 6 = (if one then (AltParentSharedFrame.block one a b u v prev 1).c else (AltParentSharedFrame.block one a b u v prev 1).c+(if prev=1 then (if one then v-b else b-v) else (if one then v-b else b-v)-(if one then a-u else u)))+(if one then -prev else prev) • (if one then u else a) := rfl
theorem dirv0 (one : Bool) : (directions one 0).val = (if one then 0 else 4) := by cases one <;> rfl
theorem dirv1 (one : Bool) : (directions one 1).val = 1 := by cases one <;> rfl
theorem dirv2 (one : Bool) : (directions one 2).val = 2 := by cases one <;> rfl
theorem dirv3 (one : Bool) : (directions one 3).val = 3 := by cases one <;> rfl
theorem dirv4 (one : Bool) : (directions one 4).val = 4 := by cases one <;> rfl
theorem dirv5 (one : Bool) : (directions one 5).val = 0 := by cases one <;> rfl
theorem dirv6 (one : Bool) : (directions one 6).val = 0 := by cases one <;> rfl

private theorem images (one : Bool) (p : Fraction) (g : Periods) (r : Register) (prev : ℤ)
    (F : Frame p r (orientation one prev) g 1) (i : Fin 7) :
    Projects p (block one g.a g.b g.u g.v prev i.val) (shape one r prev i.val) := by
  obtain ⟨i,hi⟩ := i
  dsimp only
  cases one <;> interval_cases i <;> constructor
  all_goals simp only [shape,block,AltParentSharedFrame.shape,dirv0,dirv1,dirv2,dirv3,dirv4,dirv5,dirv6,
    corner0,corner1,corner2,corner3,corner4,corner5,corner6,sblock0,sblock1,sblock2,sblock3,sblock4,
    ↓reduceIte,Bool.false_eq_true]
  all_goals try simp only [Nat.cast_zero,zero_smul]
  all_goals repeat' first | exact F.a | exact F.b | exact F.u | exact F.v | exact Image.zero _
                          | apply Image.add | apply Image.sub | apply Image.smul | split

private theorem periods_mem (one : Bool) (i : Fin 7) : FromPeriods one (fun r e => shape one r e i.val) := by
  intro L r prev a b u v _ _
  obtain ⟨i,hi⟩ := i
  dsimp only
  cases one <;> interval_cases i <;> constructor
  all_goals simp only [shape,AltParentSharedFrame.shape,dirv0,dirv1,dirv2,dirv3,dirv4,dirv5,dirv6,
    corner0,corner1,corner2,corner3,corner4,corner5,corner6,sblock0,sblock1,sblock2,sblock3,sblock4,
    ↓reduceIte,Bool.false_eq_true]
  all_goals repeat' first | assumption | exact L.zero_mem | apply L.add_mem | apply L.sub_mem
                          | apply L.zsmul_mem | split

/-- Actual site membership in each polygon is equivalent to its four register inequalities. -/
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
      (∀ i : Fin 7, (shape one r prev i.val).lattice r (orientation one prev) par sec) ∧
      (∀ i : Fin 7, (B i.val).mem z ↔ (shape one r prev i.val).contains r par sec) ∧
      (∀ i : Fin 7, Projects p (B i.val) (shape one r prev i.val)) := by
  intro w t P prev p r par sec B
  let g := periods t
  obtain ⟨reg,sign,mult,_,_,_⟩ := AltParentSharedFrame.at_site x xs one nw z
  have pre := CorrectedMixedPlacement.stem_at_exit w one
  have F := CorrectedPlacementFrames.word t w one pre (chart p (representative z))
  dsimp only at F
  rw [show length t=1 from CorrectedMixedPlacement.run w one] at F
  have hm : 0<scale p := lt_of_lt_of_le (by decide : (0:ℤ)<7) reg.scale
  have axes : g.a=vP1 t ∧ g.b=vP2 t ∧ g.u=vQ1 t ∧ g.v=vQ2 t := by simp [g,t,CorrectedEvenPlacement.periods,pre]
  refine ⟨reg,sign,mult,?_,?_,?_⟩
  · intro i
    exact CorrectedRegisterLattice.from_periods w one par sec 1 (representative z) (representative_even z)
      (fun R E => shape one R E i.val) (periods_mem one i)
  · intro i
    have a := AltParentSharedFrame.aligned x xs one prev (directions one i.val)
    have ft := AltParentSharedFrame.fits_at (shape one r prev i.val).corner one r prev sign par sec reg (directions one i.val)
    have h := (Projects.band_iff (r := r) (s := block one g.a g.b g.u g.v prev i.val) z sec
        (images one p g r prev F i) a hm rfl).trans
      (CorrectedRegisterFaces.shape_iff _ _ _ _ ft)
    simpa only [B,←axes.1,←axes.2.1,←axes.2.2.1,←axes.2.2.2] using h
  · intro i
    simpa only [B,←axes.1,←axes.2.1,←axes.2.2.1,←axes.2.2.2] using images one p g r prev F i

end FLatticePaper.Tiles.AltParentMinusFrame
