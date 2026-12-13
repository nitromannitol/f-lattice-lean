import FLatticePaper.Tiles.AltParentLowerFrame
import Mathlib.Tactic.ClearExcept

/-! The lower standard contact with the selected even grandparent. -/

namespace FLatticePaper.Tiles.AltParentLowerTests

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests AltParentLowerFrame Lean

private abbrev Yes (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape .afterTwo r e i).bounds r par sec j true
private abbrev No (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape .afterTwo r e 3).bounds r par sec j false

private structure Frame (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 4, (shape .afterTwo r e i.val).lattice r e par sec

private abbrev gap {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (i j : Fin 4) (l t : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t 0

local macro "use_bounds" "[" xs:term,* "]" : tactic => do
  let facts := xs.getElems
  let ns := facts.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let steps ← (ns.zip facts).mapM fun (n,f) => `(tactic| have $n := $f)
  `(tactic| (
    $[$steps:tactic]*
    clear * - $ns:ident*
    norm_num [shape,block,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
      oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at $ns:ident*
    all_goals omega))

private theorem valid {r : Register} {e : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r e par sec)
    (sign : e=1 ∨ e= -1) (i j : Fin 4) : ((shape .afterTwo r e i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,block,Shape.line,Shape.probe,Probe.line,Line.valid] at p q ⊢ <;> omega

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, gap h 3 0 0 0, gap h 3 0 1 0, n 0, n 6, n 7, q 0 0, q 1 4, q 3 0, q 3 1, q 3 2, q 3 3, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, n 0, n 5, q 0 0, q 1 2, q 1 3, q 1 4, q 1 5, q 3 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowFirst3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, n 5, q 0 0, q 1 4, q 3 0, q 3 3, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond2 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenLowSecond3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

private theorem directEvenLow {r : Register} (h : Frame r 1 false 0) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenLowFirst0 h q p n
    · exact directEvenLowFirst1 h q n
    · exact directEvenLowFirst2 h q p n
    · exact directEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenLowSecond0 h p n
    · exact directEvenLowSecond1 h q n
    · exact directEvenLowSecond2 h p n
    · exact directEvenLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, gap h 3 0 0 0, n 5, n 6, q 1 0, q 1 3, q 3 0, q 3 1, q 3 2, q 3 3, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, n 5, q 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleFirst3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 5, q 1 0, q 1 3, q 3 0, q 3 2, q 3 3, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond2 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenMiddleSecond3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

private theorem directEvenMiddle {r : Register} (h : Frame r 1 false 1) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenMiddleFirst0 h q p n
    · exact directEvenMiddleFirst1 h q n
    · exact directEvenMiddleFirst2 h q p n
    · exact directEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenMiddleSecond0 h q p
    · exact directEvenMiddleSecond1 h q n
    · exact directEvenMiddleSecond2 h p n
    · exact directEvenMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, gap h 3 0 0 0, n 0, n 5, n 6, q 0 0, q 1 0, q 3 3, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, n 5, q 1 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighFirst3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, n 5, q 1 3, q 3 0, q 3 1, q 3 2, q 3 3, p 0 0, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, n 0, q 1 0, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, h.regular.scaleParity, n 0, q 1 0, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directEvenHighSecond3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

private theorem directEvenHigh {r : Register} (h : Frame r 1 false 2) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directEvenHighFirst0 h q p n
    · exact directEvenHighFirst1 h q n
    · exact directEvenHighFirst2 h q p n
    · exact directEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directEvenHighSecond0 h p n
    · exact directEvenHighSecond1 h q p n
    · exact directEvenHighSecond2 h q p n
    · exact directEvenHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 3 0 0 0, gap h 3 0 1 0, n 0, n 6, n 7, q 2 6, q 3 0, q 3 1, p 0 0, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.num, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 6, q 1 5, q 2 6, q 3 0, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowFirst3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  use_bounds [h.regular.den, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, n 0, n 6, q 1 3, q 3 0, q 3 4, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond2 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddLowSecond3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

private theorem directOddLow {r : Register} (h : Frame r 1 true 0) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddLowFirst0 h q p n
    · exact directOddLowFirst1 h q n
    · exact directOddLowFirst2 h q p n
    · exact directOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddLowSecond0 h p n
    · exact directOddLowSecond1 h q n
    · exact directOddLowSecond2 h p n
    · exact directOddLowSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 3 0 0 0, gap h 3 0 1 0, n 0, n 6, n 7, q 1 0, q 2 6, q 3 2, q 3 3, q 3 4, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, n 6, q 1 4, q 2 6, q 3 0, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleFirst3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 6, q 1 0, q 3 4, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond2 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddMiddleSecond3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

private theorem directOddMiddle {r : Register} (h : Frame r 1 true 1) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddMiddleFirst0 h q p n
    · exact directOddMiddleFirst1 h q n
    · exact directOddMiddleFirst2 h q p n
    · exact directOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddMiddleSecond0 h q p
    · exact directOddMiddleSecond1 h q n
    · exact directOddMiddleSecond2 h p n
    · exact directOddMiddleSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 3 0 0 0, gap h 3 0 1 0, n 0, n 6, n 7, q 3 0, q 3 1, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, n 5, q 1 4, q 3 0, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighFirst3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, n 5, q 1 3, q 3 0, q 3 1, q 3 2, q 3 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond2 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem directOddHighSecond3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

private theorem directOddHigh {r : Register} (h : Frame r 1 true 2) :
    Cover (fun i => (shape .afterTwo r 1 i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact directOddHighFirst0 h q p n
    · exact directOddHighFirst1 h q n
    · exact directOddHighFirst2 h q p n
    · exact directOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact directOddHighSecond0 h p n
    · exact directOddHighSecond1 h q n
    · exact directOddHighSecond2 h p n
    · exact directOddHighSecond3 h q p

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 1 0 1 0, n 0, n 4, n 5, q 1 4, q 2 0, q 2 4, p 0 0, p 0 1, p 0 3, p 0 4, p 0 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddY, h.regular.scale, n 0, n 6, q 1 4, q 2 0, q 2 4, p 0 3, p 0 4, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowFirst3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 6, q 1 5, q 3 6, p 0 0, p 0 1, p 0 5, p 0 6, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenLowSecond3 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, p 3 0]

private theorem reverseEvenLow {r : Register} (h : Frame r (-1) false 0) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenLowFirst0 h q p n
    · exact reverseEvenLowFirst1 h q n
    · exact reverseEvenLowFirst2 h q p n
    · exact reverseEvenLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenLowSecond0 h p n
    · exact reverseEvenLowSecond1 h q n
    · exact reverseEvenLowSecond2 h q p
    · exact reverseEvenLowSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 1 0 1 0, gap h 3 0 0 (-1), n 5, n 6, q 1 5, q 2 0, q 2 4, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 6, q 1 5, q 2 0, q 2 4, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleFirst3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, n 6, q 0 0, q 1 6, q 2 0, q 3 6, p 0 1, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenMiddleSecond3 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, p 3 0]

private theorem reverseEvenMiddle {r : Register} (h : Frame r (-1) false 1) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleFirst0 h q p n
    · exact reverseEvenMiddleFirst1 h q n
    · exact reverseEvenMiddleFirst2 h q p n
    · exact reverseEvenMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenMiddleSecond0 h q p
    · exact reverseEvenMiddleSecond1 h q n
    · exact reverseEvenMiddleSecond2 h q p
    · exact reverseEvenMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, gap h 1 0 1 0, gap h 3 0 0 (-1), n 0, n 5, n 6, q 2 0, q 2 4, p 0 0, p 0 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 6, q 1 5, q 2 0, q 2 4, p 0 0, p 0 1, p 0 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighFirst3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, n 0, n 6, q 1 5, q 1 6, q 2 0, q 3 6, p 0 0, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseEvenHighSecond3 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, p 3 0]

private theorem reverseEvenHigh {r : Register} (h : Frame r (-1) false 2) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r false 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseEvenHighFirst0 h q p n
    · exact reverseEvenHighFirst1 h q n
    · exact reverseEvenHighFirst2 h q p n
    · exact reverseEvenHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseEvenHighSecond0 h p n
    · exact reverseEvenHighSecond1 h q n
    · exact reverseEvenHighSecond2 h q p
    · exact reverseEvenHighSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddY, gap h 1 0 1 0, n 0, n 4, n 5, q 1 0, q 2 0, q 2 1, q 2 2, q 2 3, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 5, q 1 4, q 2 0, q 2 1, q 2 2, q 2 3, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowFirst3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 5, q 1 5, p 0 0, p 0 1, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddLowSecond3 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, p 3 0]

private theorem reverseOddLow {r : Register} (h : Frame r (-1) true 0) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 0) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddLowFirst0 h q p n
    · exact reverseOddLowFirst1 h q n
    · exact reverseOddLowFirst2 h q p n
    · exact reverseOddLowFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddLowSecond0 h p n
    · exact reverseOddLowSecond1 h q n
    · exact reverseOddLowSecond2 h q p
    · exact reverseOddLowSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, gap h 1 0 1 0, n 4, n 5, q 1 0, q 1 4, q 2 0, q 2 2, q 2 3, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 5, q 1 0, q 1 4, q 2 0, q 2 2, q 2 3, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleFirst3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, n 5, q 1 5, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddMiddleSecond3 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, p 3 0]

private theorem reverseOddMiddle {r : Register} (h : Frame r (-1) true 1) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 1) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleFirst0 h q p n
    · exact reverseOddMiddleFirst1 h q n
    · exact reverseOddMiddleFirst2 h q p n
    · exact reverseOddMiddleFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddMiddleSecond0 h p n
    · exact reverseOddMiddleSecond1 h q n
    · exact reverseOddMiddleSecond2 h q p
    · exact reverseOddMiddleSecond3 h p n

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.num, h.regular.oddDiff, gap h 1 0 1 0, n 4, n 5, q 1 4, q 2 0, q 2 4, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.num, h.regular.oddDiff, n 6, q 1 4, q 2 0, q 2 4, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighFirst3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, n 0, n 6, q 1 5, q 2 0, q 3 6, p 0 0, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem reverseOddHighSecond3 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, p 3 0]

private theorem reverseOddHigh {r : Register} (h : Frame r (-1) true 2) :
    Cover (fun i => (shape .afterTwo r (-1) i).contains r true 2) := by
  intro q heads
  by_contra hn
  have ok := valid h (by decide)
  have q := Shape.inside_bounds _ _ _ _ (ok 0) q
  have no := Shape.outside_bounds _ _ _ _ (ok 3) hn
  rcases heads with p|p
  · have p := Shape.inside_bounds _ _ _ _ (ok 1) p
    rcases no with n|n|n|n
    · exact reverseOddHighFirst0 h q p n
    · exact reverseOddHighFirst1 h q n
    · exact reverseOddHighFirst2 h q p n
    · exact reverseOddHighFirst3 h q p n
  · have p := Shape.inside_bounds _ _ _ _ (ok 2) p
    rcases no with n|n|n|n
    · exact reverseOddHighSecond0 h p n
    · exact reverseOddHighSecond1 h q n
    · exact reverseOddHighSecond2 h q p
    · exact reverseOddHighSecond3 h p n

/-- Whenever the lower standard copy meets the head, the site also belongs to the vertically
adjacent copy of the same grandparent inside the head. -/
theorem cover (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Regular r false sec)
    (sign : e=1 ∨ e= -1) (multiple : r.M ∣ r.S)
    (lattice : ∀ i : Fin 4, (shape .afterTwo r e i.val).lattice r e par sec) :
    Cover (fun i => (shape .afterTwo r e i).contains r par sec) := by
  have frame : Frame r e par sec := ⟨h,multiple,lattice⟩
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow frame, directEvenMiddle frame, directEvenHigh frame, directOddLow frame, directOddMiddle frame, directOddHigh frame, reverseEvenLow frame, reverseEvenMiddle frame, reverseEvenHigh frame, reverseOddLow frame, reverseOddMiddle frame, reverseOddHigh frame]

end FLatticePaper.Tiles.AltParentLowerTests
