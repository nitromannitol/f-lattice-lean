import FLatticePaper.Tiles.AltParentMinusFrame
import Mathlib.Tactic.ClearExcept

/-! The overlap with the two common grandparents and its vertical boundary coordinate. -/

namespace FLatticePaper.Tiles.AltParentMinusBounds

open FLatticePaper.Farey FLatticePaper.Construction CorrectedRegisterDiagram CorrectedLevelTests AltParentMinusFrame Lean

structure Frame (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r one sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape one r prev i.val).lattice r (orientation one prev) par sec

abbrev Inside (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape one r prev i).bounds r par sec j true

abbrev Outside (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape one r prev i).bounds r par sec j false

abbrev gap {one : Bool} {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3}
    (h : Frame one r prev par sec) (i : Fin 7) (j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0

def right (one : Bool) (e : ℤ) : Bool := if one then decide (e= -1) else decide (e=1)

def doubleX (u : Site) : Site := (2*u.1,u.2)

def pixel (r : Register) (z : Site) : Site :=
  ((r.d+r.n)*z.1+(r.d-r.n)*z.2,r.d*z.2-r.n*z.1)

/-- The cutoff for the left vertical string is at one on the odd checkerboard and one plus i on the even one.
For the right string first take the half-turn in the odd grandparent. -/
def testPoint (one : Bool) (r : Register) (e : ℤ) (par : Bool) : Site :=
  let g := shape one r e 3
  let z := doubleX ((r.X,r.Y)-g.corner)+pixel r (if par then (1,0) else 0)
  let y := if right one e then doubleX (g.a+g.b)+pixel r (1,-1)-z else z
  y-pixel r (if par then (1,0) else (1,1))

def level (one : Bool) (r : Register) (e : ℤ) (par : Bool) : ℤ := -(testPoint one r e par).1
def signed (one : Bool) (r : Register) (e : ℤ) (par : Bool) : ℤ := 2*e*(testPoint one r e par).2
def width (one : Bool) (r : Register) : ℤ := if one then 2*r.T-r.M else r.M-2*r.T

scoped macro "minus_bounds" "[" xs:term,* "]" : tactic => do
  let facts := xs.getElems
  let ns := facts.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let steps ← (ns.zip facts).mapM fun (n,f) => `(tactic| have $n := $f)
  `(tactic| (
    $[$steps:tactic]*
    clear * - $ns:ident*
    norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
      AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
      bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at $ns:ident*
    all_goals omega))

set_option maxHeartbeats 400000 in
theorem valid {one : Bool} {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3}
    (h : Frame one r prev par sec) (sg : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) :
    ((shape one r prev i.val).line r par sec j).valid := by
  have H := h.regular.oddSize
  have E := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  cases one <;> rcases sg with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,block,corner,directions,AltParentSharedFrame.shape,AltParentSharedFrame.block,
    orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at H E ⊢ <;> omega

end FLatticePaper.Tiles.AltParentMinusBounds
