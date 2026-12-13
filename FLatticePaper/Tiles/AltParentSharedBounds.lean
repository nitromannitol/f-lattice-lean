import FLatticePaper.Tiles.AltParentSharedFrame
import Mathlib.Tactic.ClearExcept

/-! Face inequalities for the two common standard subtiles in Case 3. -/

namespace FLatticePaper.Tiles.AltParentSharedBounds

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests AltParentSharedFrame Lean

structure Frame (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r one sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 5, (shape one r prev i.val).lattice r (orientation one prev) par sec

abbrev Inside (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape one r prev i).bounds r par sec j true

abbrev Outside (one : Bool) (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape one r prev i).bounds r par sec j false

abbrev gap {one : Bool} {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3}
    (h : Frame one r prev par sec) (i : Fin 5) (j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0

/-- Vertical coordinate relative to the reflected bottom string, on either checkerboard. -/
def height (r : Register) (e : ℤ) (par : Bool) : ℤ :=
  r.Y-(shape false r e 4).corner.2-2*r.T+r.d+(if par then 0 else r.n)

/-- Signed doubled horizontal coordinate at the same origin. -/
def horizontal (r : Register) (e : ℤ) (par : Bool) : ℤ :=
  e*(2*(r.X-(shape false r e 4).corner.1-e)+(if par then 0 else -(r.d+r.n))+(r.d-r.n))

/-- Keep only the register faces and lattice inequalities used by one contradiction. -/
scoped macro "common_bounds" "[" xs:term,* "]" : tactic => do
  let facts := xs.getElems
  let ns := facts.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let steps ← (ns.zip facts).mapM fun (n,f) => `(tactic| have $n := $f)
  `(tactic| (
    $[$steps:tactic]*
    clear * - $ns:ident*
    norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
      oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at $ns:ident*
    all_goals omega))

set_option maxHeartbeats 400000 in
theorem valid {one : Bool} {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3}
    (h : Frame one r prev par sec) (sg : prev=1 ∨ prev= -1) (i : Fin 5) (j : Fin 4) :
    ((shape one r prev i.val).line r par sec j).valid := by
  have H := h.regular.oddSize
  have E := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  cases one <;> rcases sg with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,block,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at H E ⊢ <;> omega

end FLatticePaper.Tiles.AltParentSharedBounds
