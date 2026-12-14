import FLatticePaper.Tiles.LSlotFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `+` at a `1` exit against the faces of
the Q slot it replaces (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LSlotTestsOnePlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LSlotFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) true 4).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 5, (shape r true prev (decide (orientation true prev ≠ 1)) true i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 5) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 5) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) true i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

set_option hygiene false in
local macro "close_case" : tactic =>
  `(tactic| (all_goals first | omega | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;> rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;> omega)))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact3 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact4 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact5 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact6 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact7 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact9 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact14 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact15 {r : Register} (b0 : No r 1 false 0 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact16 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact23 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact30 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact33 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact35 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact39 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact40 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact45 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact48 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact49 {r : Register} (b0 : Frame r 1 false 1) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X - (r.M - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact50 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 5

private theorem fact51 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 6

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact57 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact58 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact61 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : No r 1 false 1 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact63 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact64 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact66 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact67 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact68 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact69 {r : Register} (b0 : Yes r 1 false 1 1) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact73 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact75 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact76 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact78 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact79 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 1) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact89 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact90 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact91 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact92 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact93 {r : Register} (b0 : Frame r 1 false 2) :
    0 < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 0 ∨ r.X - (r.M - r.S) + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.S) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact94 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 5

private theorem fact95 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.M - r.S - r.X) := by
  normalize_fact b0 6

private theorem fact96 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact97 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact98 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact99 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact101 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact103 {r : Register} (b0 : Frame r 1 false 2) :
    r.M - r.S < r.X ∨ r.X < r.M - r.S ∨ r.Y ≤ -r.M ∨ 0 ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact104 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < r.M - r.S ∨ r.Y < 0 := by
  normalize_fact b0 5

private theorem fact105 {r : Register} (b0 : No r 1 false 2 2) :
    r.X - (r.M - r.S) < 1 ∨ 2 * (r.S + r.T) < -r.Y := by
  normalize_fact b0 6

private theorem fact106 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact108 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact109 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Yes r 1 false 2 1) :
    -1 < r.Y + 2 * r.n ∨ r.n + r.d + (r.M - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact111 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M < r.X ∨ 0 ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact113 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact114 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact115 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact116 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact117 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact119 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact121 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact122 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact123 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact131 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact132 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact134 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact135 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact136 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact137 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact138 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact139 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact140 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact141 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact142 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact143 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact144 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact145 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact146 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact147 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact148 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact149 {r : Register} (b0 : Yes r 1 true 0 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact150 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact151 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact154 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact155 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact156 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact158 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact159 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T < r.X - (r.M - r.S) + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact160 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact161 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact162 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact166 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact167 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact168 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact169 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact170 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact171 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) < 2 * r.S - r.M ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact174 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact175 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact176 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact177 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact178 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact179 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact181 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact182 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact183 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact185 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact186 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) < 0 ∨ r.Y < -(2 * r.d) := by
  normalize_fact b0 5

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact188 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact189 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact190 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact191 {r : Register} (b0 : Frame r 1 true 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact192 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact193 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact194 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact195 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact196 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact197 {r : Register} (b0 : Yes r 1 true 1 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact198 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact199 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact200 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact201 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact202 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact203 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact204 {r : Register} (b0 : Frame r 1 true 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact205 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T < r.X - (r.M - r.S) + r.n ∨ 0 < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact206 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact207 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y < 2 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact208 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact209 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact210 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact211 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact212 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact213 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact214 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact216 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact217 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact219 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact220 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact221 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) < 0 ∨ r.d < r.M - r.S - r.X := by
  normalize_fact b0 5

private theorem fact222 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (-r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact224 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact225 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact226 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact227 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact228 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact230 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact231 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.X - (r.M - r.S) + r.n ∨ r.X - (r.M - r.S) + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact232 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.S) + r.n < 0 ∨ r.Y < r.n + r.d := by
  normalize_fact b0 5

private theorem fact233 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.S) + r.n < 1 ∨ 2 * (r.S + r.T) + r.Y < r.n + r.d := by
  normalize_fact b0 6

private theorem fact234 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact235 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact236 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact237 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact238 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact239 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) < r.M - r.S - r.X := by
  normalize_fact b0 4

private theorem fact240 {r : Register} (b0 : Yes r 1 true 2 1) :
    -2 < r.Y + (r.d - r.n) ∨ r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact241 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact242 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 < r.X - r.M + r.n ∨ r.n + r.d ≤ r.Y := by
  normalize_fact b0 2 5

private theorem fact243 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact244 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact245 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact246 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact247 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact248 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact249 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact250 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact251 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact252 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact253 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - r.M + (r.d + -r.n) < r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact254 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact255 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact258 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact259 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact260 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact261 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact262 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) < 2 * r.S - r.M ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact263 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact264 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact265 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact266 {r : Register} (b0 : Frame r (-1) false 0) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact267 {r : Register} (b0 : Frame r (-1) false 0) :
    r.S + r.T + r.n < r.X ∨ r.X < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact268 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact269 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact270 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact271 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact272 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact273 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact274 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact275 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact276 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact277 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact278 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact279 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact280 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact281 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact282 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact283 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact284 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact285 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact287 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact288 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact289 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact290 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact291 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact292 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact293 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact294 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact295 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact296 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact297 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact298 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact299 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact300 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact301 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact302 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact304 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact306 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact309 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact310 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact311 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - 2 * r.T + 2 * r.n < 2 * r.S - r.M ∨ r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact313 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact314 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact315 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact316 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact317 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact320 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact321 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact322 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact324 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact325 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact326 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact327 {r : Register} (b0 : Frame r (-1) false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact328 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact329 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact330 {r : Register} (b0 : Frame r (-1) false 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact331 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact333 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact334 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact335 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact336 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact337 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact338 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact339 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact340 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact342 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact343 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact344 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact347 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact348 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact350 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact356 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact357 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact358 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact359 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact360 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact361 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact362 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n < 1 ∨ r.S + r.T < r.X + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact363 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact365 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact366 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact367 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact368 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact370 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact371 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact372 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T + r.n < r.X ∨ r.Y + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact373 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact374 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact375 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact376 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact377 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact378 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact379 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y + 2 * r.n < 0 ∨ 0 < r.X + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact380 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -1 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y + 2 * r.n ∨ r.X + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact382 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact383 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact384 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact385 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X < 0 ∨ 0 < r.Y := by
  normalize_fact b0 5

private theorem fact386 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact387 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact389 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact390 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -1 < r.X ∨ r.Y ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact391 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact392 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact394 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact396 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact397 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact399 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact400 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact403 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 + (2 * r.S - r.M) ∨ r.M - r.T + 1 + (r.T - r.M) - r.X + r.T ≤ r.d := by
  normalize_fact b0 1 4

private theorem fact404 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact405 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact406 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact407 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact408 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact409 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact410 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact411 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact412 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact413 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact414 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact415 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact416 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact417 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact418 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact419 {r : Register} (b0 : Frame r (-1) true 0) :
    r.S + r.T < r.X + r.n ∨ r.X + r.n < r.S + r.T ∨ r.M + (r.Y + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact420 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact421 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T - (r.X + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact422 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact423 {r : Register} (b0 : Frame r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact424 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact425 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact426 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact427 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact428 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact429 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact430 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact431 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact432 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact433 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact434 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact435 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact436 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact437 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact439 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact440 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact445 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact446 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact447 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact450 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact451 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact453 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 1) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact455 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact456 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact457 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact458 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact461 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact462 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact463 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact464 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact465 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact467 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact468 {r : Register} (b0 : Frame r (-1) true 1) :
    r.S + r.T < r.X + r.n ∨ r.X + r.n < r.S + r.T ∨ r.M + (r.Y + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact469 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T < r.X + r.n ∨ r.Y + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact470 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T - (r.X + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact471 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact472 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact473 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact476 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact477 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X + r.n < r.T ∨ 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact478 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact479 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact480 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact481 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -3 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact482 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact483 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact485 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact486 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact487 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact490 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact491 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact492 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact493 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact495 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - 2 * r.T < 1 + (2 * r.S - r.M) ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact496 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact497 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact498 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact499 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact500 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact501 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact502 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.Y - 1 + (r.d - r.n) ∨ r.Y - 1 + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 0 0 0 0 1

private theorem fact503 {r : Register} (b0 : Frame r (-1) true 2) :
    r.S + r.T < r.X + (r.d + -r.n) ∨ r.X + (r.d + -r.n) < r.S + r.T ∨ r.Y + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact504 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) < 1 ∨ r.S + r.T < r.X + r.d := by
  normalize_fact b0 6

private theorem fact505 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X + r.d := by
  normalize_fact b0 7

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - r.T + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact510 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact511 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact512 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact513 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact514 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact515 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact516 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact517 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -1 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact518 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.Y + (r.d - r.n) ∨ r.X + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact519 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact521 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact522 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact523 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact525 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact526 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact527 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact528 {r : Register} (b0 : Frame r (-1) true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact529 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact530 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X + r.n < 0 ∨ 0 < r.Y + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact531 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y < 2 * r.T ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact534 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact535 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact538 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact539 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact545 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y - 2 * r.T < 2 * r.S - r.M ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 n; have f4 := fact4 q
  have f5 := fact5 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact6 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact8 h; have f4 := fact2 h
  have f5 := fact9 n; have f6 := fact10 q; have f7 := fact5 q; have f8 := fact11 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 2) : False := by
  have f0 := fact12 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact2 h
  have f4 := fact13 h; have f5 := fact14 n; have f6 := fact15 n; have f7 := fact4 q
  have f8 := fact10 q; have f9 := fact5 q; have f10 := fact11 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 3) : False := by
  have f0 := fact6 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact8 h; have f4 := fact2 h
  have f5 := fact16 n; have f6 := fact4 q; have f7 := fact10 q; have f8 := fact11 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact6 h; have f3 := fact12 h
  have f4 := fact7 h; have f5 := fact19 h; have f6 := fact20 h; have f7 := fact1 h
  have f8 := fact8 h; have f9 := fact2 h; have f10 := fact21 h; have f11 := fact22 h
  have f12 := fact23 n; have f13 := fact24 n; have f14 := fact3 n; have f15 := fact25 q
  have f16 := fact26 q; have f17 := fact27 q; have f18 := fact28 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact21 h; have f1 := fact22 h; have f2 := fact9 n; have f3 := fact29 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact21 h; have f6 := fact30 n; have f7 := fact31 q
  have f8 := fact29 q; have f9 := fact32 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact19 h
  have f4 := fact1 h; have f5 := fact8 h; have f6 := fact2 h; have f7 := fact21 h
  have f8 := fact16 n; have f9 := fact33 n; have f10 := fact25 q; have f11 := fact29 q
  have f12 := fact34 q; have f13 := fact28 q; have f14 := fact35 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact12 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact23 n; have f5 := fact36 q; have f6 := fact37 q; have f7 := fact38 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 1) : False := by
  have f0 := fact18 h; have f1 := fact39 h; have f2 := fact12 h; have f3 := fact1 h
  have f4 := fact8 h; have f5 := fact2 h; have f6 := fact9 n; have f7 := fact40 q
  have f8 := fact37 q; have f9 := fact38 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact6 h; have f1 := fact7 h; have f2 := fact1 h; have f3 := fact8 h; have f4 := fact2 h
  have f5 := fact30 n; have f6 := fact36 q; have f7 := fact40 q; have f8 := fact37 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 3) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact16 n; have f6 := fact38 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 0) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact8 h; have f5 := fact2 h; have f6 := fact23 n; have f7 := fact41 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 1) : False := by
  have f0 := fact12 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact9 n; have f5 := fact42 q; have f6 := fact43 q; have f7 := fact44 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 2) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact8 h; have f5 := fact2 h; have f6 := fact30 n; have f7 := fact41 q
  have f8 := fact42 q; have f9 := fact43 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 3) : False := by
  have f0 := fact6 h; have f1 := fact12 h; have f2 := fact7 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact33 n; have f6 := fact42 q; have f7 := fact43 q
  have f8 := fact44 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q n
    · exact cell_p00_0_1 h q n
    · exact cell_p00_0_2 h q n
    · exact cell_p00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q n
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q n
    · exact cell_p00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q n
    · exact cell_p00_2_1 h q n
    · exact cell_p00_2_2 h q n
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q n
    · exact cell_p00_3_1 h q n
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 0) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact50 n; have f6 := fact51 n; have f7 := fact52 q
  have f8 := fact53 q; have f9 := fact54 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact57 h
  have f4 := fact47 h; have f5 := fact48 h; have f6 := fact58 n; have f7 := fact59 q
  have f8 := fact53 q; have f9 := fact54 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 2) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact48 h
  have f4 := fact60 h; have f5 := fact61 n; have f6 := fact62 n; have f7 := fact52 q
  have f8 := fact59 q; have f9 := fact53 q; have f10 := fact54 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 3) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact57 h
  have f4 := fact47 h; have f5 := fact48 h; have f6 := fact64 n; have f7 := fact52 q
  have f8 := fact59 q; have f9 := fact54 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact63 h; have f1 := fact65 h; have f2 := fact55 h; have f3 := fact56 h
  have f4 := fact45 h; have f5 := fact46 h; have f6 := fact66 h; have f7 := fact57 h
  have f8 := fact47 h; have f9 := fact48 h; have f10 := fact67 h; have f11 := fact68 n
  have f12 := fact50 n; have f13 := fact69 q; have f14 := fact70 q; have f15 := fact71 q
  have f16 := fact72 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 1) : False := by
  have f0 := fact67 h; have f1 := fact73 h; have f2 := fact58 n; have f3 := fact74 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact66 h; have f5 := fact57 h; have f6 := fact47 h; have f7 := fact67 h
  have f8 := fact75 h; have f9 := fact76 n; have f10 := fact77 q; have f11 := fact74 q
  have f12 := fact78 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact63 h; have f1 := fact65 h; have f2 := fact56 h; have f3 := fact45 h
  have f4 := fact46 h; have f5 := fact66 h; have f6 := fact57 h; have f7 := fact47 h
  have f8 := fact67 h; have f9 := fact64 n; have f10 := fact79 n; have f11 := fact69 q
  have f12 := fact80 q; have f13 := fact71 q; have f14 := fact72 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 0) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact66 h; have f5 := fact57 h; have f6 := fact47 h; have f7 := fact68 n
  have f8 := fact81 q; have f9 := fact82 q; have f10 := fact83 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 1) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact48 h; have f7 := fact58 n
  have f8 := fact84 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact48 h; have f7 := fact67 h
  have f8 := fact76 n; have f9 := fact82 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 3) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact64 n; have f7 := fact83 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 0) : False := by
  have f0 := fact55 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact48 h; have f7 := fact68 n
  have f8 := fact85 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 1) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact66 h; have f5 := fact57 h; have f6 := fact47 h; have f7 := fact58 n
  have f8 := fact86 q; have f9 := fact87 q; have f10 := fact88 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 2) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact48 h; have f7 := fact76 n
  have f8 := fact85 q; have f9 := fact86 q; have f10 := fact87 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 3) : False := by
  have f0 := fact63 h; have f1 := fact56 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact57 h; have f5 := fact47 h; have f6 := fact75 h; have f7 := fact79 n
  have f8 := fact86 q; have f9 := fact87 q; have f10 := fact88 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q n
    · exact cell_p01_0_1 h q n
    · exact cell_p01_0_2 h q n
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q n
    · exact cell_p01_1_1 h q n
    · exact cell_p01_1_2 h q n
    · exact cell_p01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q n
    · exact cell_p01_2_1 h q n
    · exact cell_p01_2_2 h q n
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q n
    · exact cell_p01_3_1 h q n
    · exact cell_p01_3_2 h q n
    · exact cell_p01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 0) : False := by
  have f0 := fact89 h; have f1 := fact90 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact93 h; have f5 := fact94 n; have f6 := fact95 n; have f7 := fact96 q
  have f8 := fact97 q; have f9 := fact98 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact100 h
  have f4 := fact92 h; have f5 := fact101 n; have f6 := fact102 q; have f7 := fact97 q
  have f8 := fact98 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 2) : False := by
  have f0 := fact89 h; have f1 := fact90 h; have f2 := fact91 h; have f3 := fact92 h
  have f4 := fact103 h; have f5 := fact104 n; have f6 := fact105 n; have f7 := fact96 q
  have f8 := fact97 q; have f9 := fact98 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 3) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact100 h
  have f4 := fact92 h; have f5 := fact106 n; have f6 := fact96 q; have f7 := fact102 q
  have f8 := fact98 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact107 h; have f1 := fact89 h; have f2 := fact99 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact100 h; have f6 := fact108 h; have f7 := fact109 n
  have f8 := fact94 n; have f9 := fact110 q; have f10 := fact111 q; have f11 := fact112 q
  have f12 := fact113 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact108 h; have f1 := fact114 h; have f2 := fact101 n; have f3 := fact115 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact100 h; have f5 := fact108 h; have f6 := fact116 n; have f7 := fact117 q
  have f8 := fact115 q; have f9 := fact118 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact107 h; have f1 := fact89 h; have f2 := fact99 h; have f3 := fact90 h
  have f4 := fact91 h; have f5 := fact100 h; have f6 := fact92 h; have f7 := fact108 h
  have f8 := fact106 n; have f9 := fact119 n; have f10 := fact110 q; have f11 := fact115 q
  have f12 := fact120 q; have f13 := fact112 q; have f14 := fact113 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact90 h; have f1 := fact121 h; have f2 := fact91 h; have f3 := fact100 h
  have f4 := fact109 n; have f5 := fact122 q; have f6 := fact123 q; have f7 := fact124 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact100 h; have f5 := fact92 h; have f6 := fact101 n; have f7 := fact125 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact91 h; have f3 := fact100 h
  have f4 := fact92 h; have f5 := fact116 n; have f6 := fact122 q; have f7 := fact125 q
  have f8 := fact123 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 3) : False := by
  have f0 := fact99 h; have f1 := fact90 h; have f2 := fact121 h; have f3 := fact91 h
  have f4 := fact100 h; have f5 := fact106 n; have f6 := fact124 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 0) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact100 h; have f5 := fact92 h; have f6 := fact109 n; have f7 := fact126 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 1) : False := by
  have f0 := fact90 h; have f1 := fact121 h; have f2 := fact91 h; have f3 := fact100 h
  have f4 := fact101 n; have f5 := fact127 q; have f6 := fact128 q; have f7 := fact129 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 2) : False := by
  have f0 := fact89 h; have f1 := fact99 h; have f2 := fact90 h; have f3 := fact91 h
  have f4 := fact100 h; have f5 := fact92 h; have f6 := fact116 n; have f7 := fact126 q
  have f8 := fact127 q; have f9 := fact128 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 3) : False := by
  have f0 := fact89 h; have f1 := fact90 h; have f2 := fact91 h; have f3 := fact119 n
  have f4 := fact127 q; have f5 := fact128 q; have f6 := fact129 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q n
    · exact cell_p02_0_1 h q n
    · exact cell_p02_0_2 h q n
    · exact cell_p02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q n
    · exact cell_p02_1_1 h q n
    · exact cell_p02_1_2 h q n
    · exact cell_p02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q n
    · exact cell_p02_2_1 h q n
    · exact cell_p02_2_2 h q n
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q n
    · exact cell_p02_3_1 h q n
    · exact cell_p02_3_2 h q n
    · exact cell_p02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 0) : False := by
  have f0 := fact130 h; have f1 := fact131 h; have f2 := fact132 n; have f3 := fact133 q
  have f4 := fact134 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact135 h; have f1 := fact130 h; have f2 := fact136 h; have f3 := fact137 h
  have f4 := fact131 h; have f5 := fact138 n; have f6 := fact139 q; have f7 := fact134 q
  have f8 := fact140 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 2) : False := by
  have f0 := fact135 h; have f1 := fact130 h; have f2 := fact136 h; have f3 := fact131 h
  have f4 := fact141 n; have f5 := fact133 q; have f6 := fact134 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 3) : False := by
  have f0 := fact135 h; have f1 := fact130 h; have f2 := fact136 h; have f3 := fact137 h
  have f4 := fact131 h; have f5 := fact142 n; have f6 := fact133 q; have f7 := fact139 q
  have f8 := fact140 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact144 h
  have f4 := fact136 h; have f5 := fact137 h; have f6 := fact131 h; have f7 := fact145 h
  have f8 := fact146 h; have f9 := fact147 n; have f10 := fact148 n; have f11 := fact132 n
  have f12 := fact149 q; have f13 := fact150 q; have f14 := fact151 q; have f15 := fact152 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact145 h; have f1 := fact146 h; have f2 := fact138 n; have f3 := fact153 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact136 h
  have f4 := fact131 h; have f5 := fact145 h; have f6 := fact154 h; have f7 := fact155 n
  have f8 := fact156 q; have f9 := fact153 q; have f10 := fact157 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact158 h; have f1 := fact135 h; have f2 := fact143 h; have f3 := fact130 h
  have f4 := fact144 h; have f5 := fact136 h; have f6 := fact137 h; have f7 := fact131 h
  have f8 := fact145 h; have f9 := fact146 h; have f10 := fact142 n; have f11 := fact159 n
  have f12 := fact160 n; have f13 := fact149 q; have f14 := fact161 q; have f15 := fact162 q
  have f16 := fact152 q; have f17 := fact163 q; have f18 := fact164 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact136 h
  have f4 := fact131 h; have f5 := fact147 n; have f6 := fact165 q; have f7 := fact166 q
  have f8 := fact167 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 1) : False := by
  have f0 := fact143 h; have f1 := fact130 h; have f2 := fact137 h; have f3 := fact131 h
  have f4 := fact138 n; have f5 := fact168 q; have f6 := fact166 q; have f7 := fact167 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact135 h; have f1 := fact130 h; have f2 := fact136 h; have f3 := fact137 h
  have f4 := fact131 h; have f5 := fact154 h; have f6 := fact155 n; have f7 := fact165 q
  have f8 := fact168 q; have f9 := fact166 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 3) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact136 h
  have f4 := fact131 h; have f5 := fact142 n; have f6 := fact167 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 0) : False := by
  have f0 := fact143 h; have f1 := fact130 h; have f2 := fact137 h; have f3 := fact131 h
  have f4 := fact154 h; have f5 := fact147 n; have f6 := fact169 q; have f7 := fact170 q
  have f8 := fact171 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 1) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact136 h
  have f4 := fact131 h; have f5 := fact138 n; have f6 := fact172 q; have f7 := fact170 q
  have f8 := fact171 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 2) : False := by
  have f0 := fact135 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact131 h; have f6 := fact155 n; have f7 := fact169 q
  have f8 := fact172 q; have f9 := fact170 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 3) : False := by
  have f0 := fact158 h; have f1 := fact143 h; have f2 := fact130 h; have f3 := fact144 h
  have f4 := fact137 h; have f5 := fact131 h; have f6 := fact146 h; have f7 := fact142 n
  have f8 := fact160 n; have f9 := fact173 q; have f10 := fact170 q; have f11 := fact171 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q n
    · exact cell_p10_0_1 h q n
    · exact cell_p10_0_2 h q n
    · exact cell_p10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q n
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q n
    · exact cell_p10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q n
    · exact cell_p10_2_1 h q n
    · exact cell_p10_2_2 h q n
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q n
    · exact cell_p10_3_1 h q n
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 0) : False := by
  have f0 := fact174 h; have f1 := fact175 h; have f2 := fact176 h; have f3 := fact177 h
  have f4 := fact178 n; have f5 := fact179 q; have f6 := fact180 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact182 h; have f6 := fact183 n; have f7 := fact184 q
  have f8 := fact180 q; have f9 := fact185 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 2) : False := by
  have f0 := fact174 h; have f1 := fact175 h; have f2 := fact176 h; have f3 := fact177 h
  have f4 := fact186 n; have f5 := fact179 q; have f6 := fact180 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 3) : False := by
  have f0 := fact187 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact176 h
  have f4 := fact177 h; have f5 := fact182 h; have f6 := fact188 h; have f7 := fact189 n
  have f8 := fact179 q; have f9 := fact184 q; have f10 := fact185 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact176 h; have f7 := fact177 h
  have f8 := fact182 h; have f9 := fact193 h; have f10 := fact194 h; have f11 := fact195 n
  have f12 := fact196 n; have f13 := fact178 n; have f14 := fact197 q; have f15 := fact198 q
  have f16 := fact199 q; have f17 := fact200 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 1) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact183 n; have f3 := fact201 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact182 h; have f7 := fact193 h
  have f8 := fact202 n; have f9 := fact203 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact204 h; have f1 := fact187 h; have f2 := fact181 h; have f3 := fact174 h
  have f4 := fact175 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact176 h
  have f8 := fact177 h; have f9 := fact182 h; have f10 := fact193 h; have f11 := fact194 h
  have f12 := fact188 h; have f13 := fact189 n; have f14 := fact205 n; have f15 := fact206 n
  have f16 := fact197 q; have f17 := fact207 q; have f18 := fact208 q; have f19 := fact200 q
  have f20 := fact209 q; have f21 := fact210 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 0) : False := by
  have f0 := fact187 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact192 h; have f5 := fact176 h; have f6 := fact177 h; have f7 := fact195 n
  have f8 := fact211 q; have f9 := fact212 q; have f10 := fact213 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 1) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact182 h; have f7 := fact183 n
  have f8 := fact214 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact182 h; have f7 := fact193 h
  have f8 := fact202 n; have f9 := fact212 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 3) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact189 n; have f7 := fact213 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 0) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact182 h; have f7 := fact195 n
  have f8 := fact215 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 1) : False := by
  have f0 := fact187 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact192 h; have f5 := fact176 h; have f6 := fact177 h; have f7 := fact183 n
  have f8 := fact216 q; have f9 := fact217 q; have f10 := fact218 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 2) : False := by
  have f0 := fact187 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact182 h; have f7 := fact202 n
  have f8 := fact215 q; have f9 := fact216 q; have f10 := fact217 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 3) : False := by
  have f0 := fact181 h; have f1 := fact174 h; have f2 := fact175 h; have f3 := fact190 h
  have f4 := fact176 h; have f5 := fact177 h; have f6 := fact206 n; have f7 := fact216 q
  have f8 := fact217 q; have f9 := fact218 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q n
    · exact cell_p11_0_1 h q n
    · exact cell_p11_0_2 h q n
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q n
    · exact cell_p11_1_1 h q n
    · exact cell_p11_1_2 h q n
    · exact cell_p11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q n
    · exact cell_p11_2_1 h q n
    · exact cell_p11_2_2 h q n
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q n
    · exact cell_p11_3_1 h q n
    · exact cell_p11_3_2 h q n
    · exact cell_p11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 0) : False := by
  have f0 := fact219 h; have f1 := fact220 h; have f2 := fact221 n; have f3 := fact222 q
  have f4 := fact223 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact220 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact227 n; have f6 := fact228 q; have f7 := fact223 q
  have f8 := fact229 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 2) : False := by
  have f0 := fact224 h; have f1 := fact230 h; have f2 := fact225 h; have f3 := fact226 h
  have f4 := fact231 h; have f5 := fact232 n; have f6 := fact233 n; have f7 := fact222 q
  have f8 := fact223 q; have f9 := fact229 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 3) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact220 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact234 n; have f6 := fact222 q; have f7 := fact228 q
  have f8 := fact229 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact235 h; have f1 := fact219 h; have f2 := fact224 h; have f3 := fact230 h
  have f4 := fact220 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact236 h
  have f8 := fact237 h; have f9 := fact238 n; have f10 := fact239 n; have f11 := fact221 n
  have f12 := fact240 q; have f13 := fact241 q; have f14 := fact242 q; have f15 := fact243 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact236 h; have f1 := fact237 h; have f2 := fact227 n; have f3 := fact244 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact224 h; have f1 := fact230 h; have f2 := fact245 h; have f3 := fact220 h
  have f4 := fact225 h; have f5 := fact236 h; have f6 := fact246 h; have f7 := fact247 n
  have f8 := fact248 q; have f9 := fact244 q; have f10 := fact249 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact235 h; have f1 := fact219 h; have f2 := fact224 h; have f3 := fact230 h
  have f4 := fact250 h; have f5 := fact220 h; have f6 := fact225 h; have f7 := fact226 h
  have f8 := fact236 h; have f9 := fact237 h; have f10 := fact234 n; have f11 := fact251 n
  have f12 := fact240 q; have f13 := fact252 q; have f14 := fact249 q; have f15 := fact243 q
  have f16 := fact253 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact230 h; have f3 := fact220 h
  have f4 := fact225 h; have f5 := fact238 n; have f6 := fact254 q; have f7 := fact255 q
  have f8 := fact256 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 1) : False := by
  have f0 := fact219 h; have f1 := fact230 h; have f2 := fact220 h; have f3 := fact226 h
  have f4 := fact227 n; have f5 := fact257 q; have f6 := fact255 q; have f7 := fact256 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact220 h; have f3 := fact225 h
  have f4 := fact226 h; have f5 := fact247 n; have f6 := fact254 q; have f7 := fact257 q
  have f8 := fact255 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 3) : False := by
  have f0 := fact224 h; have f1 := fact230 h; have f2 := fact245 h; have f3 := fact220 h
  have f4 := fact225 h; have f5 := fact234 n; have f6 := fact256 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 0) : False := by
  have f0 := fact219 h; have f1 := fact230 h; have f2 := fact220 h; have f3 := fact226 h
  have f4 := fact238 n; have f5 := fact258 q; have f6 := fact259 q; have f7 := fact260 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 1) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact230 h; have f3 := fact220 h
  have f4 := fact225 h; have f5 := fact227 n; have f6 := fact261 q; have f7 := fact259 q
  have f8 := fact260 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 2) : False := by
  have f0 := fact219 h; have f1 := fact224 h; have f2 := fact230 h; have f3 := fact220 h
  have f4 := fact225 h; have f5 := fact226 h; have f6 := fact247 n; have f7 := fact258 q
  have f8 := fact261 q; have f9 := fact259 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 3) : False := by
  have f0 := fact219 h; have f1 := fact230 h; have f2 := fact220 h; have f3 := fact226 h
  have f4 := fact234 n; have f5 := fact251 n; have f6 := fact262 q; have f7 := fact259 q
  have f8 := fact260 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q n
    · exact cell_p12_0_1 h q n
    · exact cell_p12_0_2 h q n
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q n
    · exact cell_p12_1_1 h q n
    · exact cell_p12_1_2 h q n
    · exact cell_p12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q n
    · exact cell_p12_2_1 h q n
    · exact cell_p12_2_2 h q n
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q n
    · exact cell_p12_3_1 h q n
    · exact cell_p12_3_2 h q n
    · exact cell_p12_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 0) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact268 n; have f6 := fact269 n; have f7 := fact270 q
  have f8 := fact271 q; have f9 := fact272 q; have f10 := fact273 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact265 h
  have f4 := fact277 h; have f5 := fact278 n; have f6 := fact271 q; have f7 := fact272 q
  have f8 := fact273 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 2) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact265 h
  have f4 := fact277 h; have f5 := fact279 n; have f6 := fact270 q; have f7 := fact271 q
  have f8 := fact272 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 3) : False := by
  have f0 := fact275 h; have f1 := fact277 h; have f2 := fact280 n; have f3 := fact270 q
  have f4 := fact273 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact281 h; have f1 := fact274 h; have f2 := fact263 h; have f3 := fact275 h
  have f4 := fact282 h; have f5 := fact265 h; have f6 := fact277 h; have f7 := fact283 h
  have f8 := fact284 h; have f9 := fact285 n; have f10 := fact268 n; have f11 := fact286 q
  have f12 := fact287 q; have f13 := fact288 q; have f14 := fact289 q; have f15 := fact290 q
  have f16 := fact291 q; have f17 := fact292 q; have f18 := fact293 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact283 h; have f1 := fact284 h; have f2 := fact278 n; have f3 := fact287 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact274 h; have f1 := fact263 h; have f2 := fact294 h; have f3 := fact275 h
  have f4 := fact264 h; have f5 := fact282 h; have f6 := fact265 h; have f7 := fact277 h
  have f8 := fact283 h; have f9 := fact284 h; have f10 := fact279 n; have f11 := fact295 n
  have f12 := fact296 n; have f13 := fact286 q; have f14 := fact287 q; have f15 := fact297 q
  have f16 := fact298 q; have f17 := fact288 q; have f18 := fact289 q; have f19 := fact299 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact274 h; have f1 := fact263 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact283 h; have f6 := fact300 n; have f7 := fact301 q
  have f8 := fact287 q; have f9 := fact302 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact263 h; have f1 := fact294 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact285 n; have f5 := fact303 q; have f6 := fact304 q; have f7 := fact305 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 1) : False := by
  have f0 := fact281 h; have f1 := fact306 h; have f2 := fact263 h; have f3 := fact276 h
  have f4 := fact265 h; have f5 := fact277 h; have f6 := fact278 n; have f7 := fact307 q
  have f8 := fact304 q; have f9 := fact305 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 2) : False := by
  have f0 := fact274 h; have f1 := fact263 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact277 h; have f5 := fact279 n; have f6 := fact304 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact276 h; have f3 := fact265 h
  have f4 := fact277 h; have f5 := fact300 n; have f6 := fact303 q; have f7 := fact307 q
  have f8 := fact305 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 0) : False := by
  have f0 := fact274 h; have f1 := fact263 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact265 h; have f5 := fact277 h; have f6 := fact285 n; have f7 := fact308 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 1) : False := by
  have f0 := fact263 h; have f1 := fact294 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact278 n; have f5 := fact309 q; have f6 := fact310 q; have f7 := fact311 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 2) : False := by
  have f0 := fact294 h; have f1 := fact264 h; have f2 := fact282 h; have f3 := fact277 h
  have f4 := fact284 h; have f5 := fact279 n; have f6 := fact296 n; have f7 := fact312 q
  have f8 := fact310 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 3) : False := by
  have f0 := fact274 h; have f1 := fact263 h; have f2 := fact275 h; have f3 := fact276 h
  have f4 := fact265 h; have f5 := fact277 h; have f6 := fact300 n; have f7 := fact308 q
  have f8 := fact309 q; have f9 := fact311 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q n
    · exact cell_m00_0_1 h q n
    · exact cell_m00_0_2 h q n
    · exact cell_m00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q n
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q n
    · exact cell_m00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q n
    · exact cell_m00_2_1 h q n
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q n
    · exact cell_m00_3_1 h q n
    · exact cell_m00_3_2 h q n
    · exact cell_m00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 0) : False := by
  have f0 := fact313 h; have f1 := fact314 h; have f2 := fact315 h; have f3 := fact316 h
  have f4 := fact317 n; have f5 := fact318 q; have f6 := fact319 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact315 h
  have f4 := fact316 h; have f5 := fact321 h; have f6 := fact322 n; have f7 := fact323 q
  have f8 := fact324 q; have f9 := fact319 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 2) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact315 h
  have f4 := fact316 h; have f5 := fact321 h; have f6 := fact325 n; have f7 := fact318 q
  have f8 := fact323 q; have f9 := fact324 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 3) : False := by
  have f0 := fact313 h; have f1 := fact314 h; have f2 := fact315 h; have f3 := fact316 h
  have f4 := fact326 n; have f5 := fact318 q; have f6 := fact319 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact327 h; have f1 := fact328 h; have f2 := fact313 h; have f3 := fact314 h
  have f4 := fact329 h; have f5 := fact330 h; have f6 := fact331 h; have f7 := fact315 h
  have f8 := fact316 h; have f9 := fact321 h; have f10 := fact332 h; have f11 := fact333 h
  have f12 := fact334 n; have f13 := fact335 n; have f14 := fact317 n; have f15 := fact336 q
  have f16 := fact337 q; have f17 := fact338 q; have f18 := fact339 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 1) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact322 n; have f3 := fact340 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact327 h; have f1 := fact320 h; have f2 := fact328 h; have f3 := fact313 h
  have f4 := fact314 h; have f5 := fact329 h; have f6 := fact331 h; have f7 := fact315 h
  have f8 := fact316 h; have f9 := fact321 h; have f10 := fact332 h; have f11 := fact333 h
  have f12 := fact341 h; have f13 := fact325 n; have f14 := fact342 n; have f15 := fact343 n
  have f16 := fact336 q; have f17 := fact344 q; have f18 := fact345 q; have f19 := fact338 q
  have f20 := fact346 q; have f21 := fact347 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact331 h; have f5 := fact315 h; have f6 := fact316 h; have f7 := fact332 h
  have f8 := fact341 h; have f9 := fact348 n; have f10 := fact349 q; have f11 := fact340 q
  have f12 := fact350 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 0) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact331 h; have f5 := fact315 h; have f6 := fact316 h; have f7 := fact334 n
  have f8 := fact351 q; have f9 := fact352 q; have f10 := fact353 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 1) : False := by
  have f0 := fact328 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact321 h; have f7 := fact322 n
  have f8 := fact354 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 2) : False := by
  have f0 := fact328 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact325 n; have f7 := fact352 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact328 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact321 h; have f7 := fact332 h
  have f8 := fact348 n; have f9 := fact353 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 0) : False := by
  have f0 := fact328 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact321 h; have f7 := fact334 n
  have f8 := fact355 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 1) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact331 h; have f5 := fact315 h; have f6 := fact316 h; have f7 := fact322 n
  have f8 := fact356 q; have f9 := fact357 q; have f10 := fact358 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 2) : False := by
  have f0 := fact328 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact343 n; have f7 := fact356 q
  have f8 := fact357 q; have f9 := fact358 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 3) : False := by
  have f0 := fact320 h; have f1 := fact313 h; have f2 := fact314 h; have f3 := fact329 h
  have f4 := fact315 h; have f5 := fact316 h; have f6 := fact321 h; have f7 := fact348 n
  have f8 := fact355 q; have f9 := fact356 q; have f10 := fact358 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q n
    · exact cell_m01_0_1 h q n
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q n
    · exact cell_m01_1_1 h q n
    · exact cell_m01_1_2 h q n
    · exact cell_m01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q n
    · exact cell_m01_2_1 h q n
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q n
    · exact cell_m01_3_1 h q n
    · exact cell_m01_3_2 h q n
    · exact cell_m01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 0) : False := by
  have f0 := fact359 h; have f1 := fact360 h; have f2 := fact361 h; have f3 := fact362 n
  have f4 := fact363 q; have f5 := fact364 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact367 h; have f5 := fact368 n; have f6 := fact369 q; have f7 := fact370 q
  have f8 := fact364 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 2) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact367 h; have f5 := fact371 n; have f6 := fact363 q; have f7 := fact369 q
  have f8 := fact370 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 3) : False := by
  have f0 := fact365 h; have f1 := fact360 h; have f2 := fact372 n; have f3 := fact363 q
  have f4 := fact364 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact373 h; have f1 := fact365 h; have f2 := fact366 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact360 h; have f6 := fact361 h; have f7 := fact367 h
  have f8 := fact376 h; have f9 := fact377 h; have f10 := fact378 n; have f11 := fact379 n
  have f12 := fact362 n; have f13 := fact380 q; have f14 := fact381 q; have f15 := fact382 q
  have f16 := fact383 q; have f17 := fact384 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact376 h; have f1 := fact377 h; have f2 := fact368 n; have f3 := fact382 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact373 h; have f1 := fact365 h; have f2 := fact366 h; have f3 := fact374 h
  have f4 := fact360 h; have f5 := fact361 h; have f6 := fact367 h; have f7 := fact376 h
  have f8 := fact377 h; have f9 := fact371 n; have f10 := fact385 n; have f11 := fact386 n
  have f12 := fact380 q; have f13 := fact382 q; have f14 := fact387 q; have f15 := fact388 q
  have f16 := fact389 q; have f17 := fact383 q; have f18 := fact390 q; have f19 := fact391 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact374 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact376 h; have f6 := fact392 n; have f7 := fact393 q
  have f8 := fact382 q; have f9 := fact394 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact374 h; have f1 := fact359 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact378 n; have f5 := fact395 q; have f6 := fact396 q; have f7 := fact397 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 1) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact374 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact367 h; have f6 := fact368 n; have f7 := fact398 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 2) : False := by
  have f0 := fact366 h; have f1 := fact374 h; have f2 := fact359 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact371 n; have f6 := fact396 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact367 h; have f5 := fact392 n; have f6 := fact395 q; have f7 := fact398 q
  have f8 := fact397 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 0) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact374 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact367 h; have f6 := fact378 n; have f7 := fact399 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 1) : False := by
  have f0 := fact374 h; have f1 := fact359 h; have f2 := fact360 h; have f3 := fact361 h
  have f4 := fact368 n; have f5 := fact400 q; have f6 := fact401 q; have f7 := fact402 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 2) : False := by
  have f0 := fact373 h; have f1 := fact365 h; have f2 := fact374 h; have f3 := fact360 h
  have f4 := fact367 h; have f5 := fact377 h; have f6 := fact371 n; have f7 := fact386 n
  have f8 := fact403 q; have f9 := fact401 q; have f10 := fact402 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 3) : False := by
  have f0 := fact365 h; have f1 := fact366 h; have f2 := fact374 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact367 h; have f6 := fact392 n; have f7 := fact399 q
  have f8 := fact400 q; have f9 := fact402 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q n
    · exact cell_m02_0_1 h q n
    · exact cell_m02_0_2 h q n
    · exact cell_m02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q n
    · exact cell_m02_1_1 h q n
    · exact cell_m02_1_2 h q n
    · exact cell_m02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q n
    · exact cell_m02_2_1 h q n
    · exact cell_m02_2_2 h q n
    · exact cell_m02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q n
    · exact cell_m02_3_1 h q n
    · exact cell_m02_3_2 h q n
    · exact cell_m02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 0) : False := by
  have f0 := fact404 h; have f1 := fact405 h; have f2 := fact406 h; have f3 := fact407 h
  have f4 := fact408 h; have f5 := fact409 n; have f6 := fact410 n; have f7 := fact411 q
  have f8 := fact412 q; have f9 := fact413 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact414 h; have f1 := fact405 h; have f2 := fact415 h; have f3 := fact406 h
  have f4 := fact407 h; have f5 := fact416 n; have f6 := fact417 q; have f7 := fact412 q
  have f8 := fact413 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 2) : False := by
  have f0 := fact414 h; have f1 := fact405 h; have f2 := fact415 h; have f3 := fact406 h
  have f4 := fact407 h; have f5 := fact418 n; have f6 := fact411 q; have f7 := fact417 q
  have f8 := fact412 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 3) : False := by
  have f0 := fact404 h; have f1 := fact405 h; have f2 := fact406 h; have f3 := fact407 h
  have f4 := fact419 h; have f5 := fact420 n; have f6 := fact421 n; have f7 := fact411 q
  have f8 := fact412 q; have f9 := fact413 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact422 h; have f1 := fact414 h; have f2 := fact404 h; have f3 := fact423 h
  have f4 := fact405 h; have f5 := fact424 h; have f6 := fact425 h; have f7 := fact415 h
  have f8 := fact406 h; have f9 := fact407 h; have f10 := fact426 h; have f11 := fact427 n
  have f12 := fact409 n; have f13 := fact428 q; have f14 := fact429 q; have f15 := fact430 q
  have f16 := fact431 q; have f17 := fact432 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact426 h; have f1 := fact433 h; have f2 := fact416 n; have f3 := fact434 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact435 h; have f1 := fact414 h; have f2 := fact404 h; have f3 := fact423 h
  have f4 := fact405 h; have f5 := fact424 h; have f6 := fact425 h; have f7 := fact415 h
  have f8 := fact406 h; have f9 := fact407 h; have f10 := fact426 h; have f11 := fact418 n
  have f12 := fact436 n; have f13 := fact428 q; have f14 := fact437 q; have f15 := fact430 q
  have f16 := fact431 q; have f17 := fact438 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact414 h; have f1 := fact404 h; have f2 := fact405 h; have f3 := fact415 h
  have f4 := fact407 h; have f5 := fact426 h; have f6 := fact439 h; have f7 := fact440 n
  have f8 := fact441 q; have f9 := fact434 q; have f10 := fact438 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact414 h; have f1 := fact404 h; have f2 := fact405 h; have f3 := fact415 h
  have f4 := fact407 h; have f5 := fact427 n; have f6 := fact442 q; have f7 := fact443 q
  have f8 := fact444 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 1) : False := by
  have f0 := fact404 h; have f1 := fact405 h; have f2 := fact406 h; have f3 := fact407 h
  have f4 := fact416 n; have f5 := fact445 q; have f6 := fact443 q; have f7 := fact444 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 2) : False := by
  have f0 := fact414 h; have f1 := fact404 h; have f2 := fact405 h; have f3 := fact415 h
  have f4 := fact407 h; have f5 := fact418 n; have f6 := fact443 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact414 h; have f1 := fact405 h; have f2 := fact415 h; have f3 := fact406 h
  have f4 := fact407 h; have f5 := fact439 h; have f6 := fact440 n; have f7 := fact442 q
  have f8 := fact445 q; have f9 := fact444 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 0) : False := by
  have f0 := fact404 h; have f1 := fact405 h; have f2 := fact406 h; have f3 := fact407 h
  have f4 := fact439 h; have f5 := fact427 n; have f6 := fact446 q; have f7 := fact447 q
  have f8 := fact448 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 1) : False := by
  have f0 := fact414 h; have f1 := fact404 h; have f2 := fact405 h; have f3 := fact415 h
  have f4 := fact407 h; have f5 := fact416 n; have f6 := fact449 q; have f7 := fact447 q
  have f8 := fact448 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 2) : False := by
  have f0 := fact404 h; have f1 := fact405 h; have f2 := fact406 h; have f3 := fact407 h
  have f4 := fact436 n; have f5 := fact449 q; have f6 := fact447 q; have f7 := fact448 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 3) : False := by
  have f0 := fact414 h; have f1 := fact404 h; have f2 := fact405 h; have f3 := fact415 h
  have f4 := fact406 h; have f5 := fact407 h; have f6 := fact440 n; have f7 := fact446 q
  have f8 := fact449 q; have f9 := fact448 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q n
    · exact cell_m10_0_1 h q n
    · exact cell_m10_0_2 h q n
    · exact cell_m10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q n
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q n
    · exact cell_m10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q n
    · exact cell_m10_2_1 h q n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q n
    · exact cell_m10_3_1 h q n
    · exact cell_m10_3_2 h q n
    · exact cell_m10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 0) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact454 h; have f5 := fact455 n; have f6 := fact456 n; have f7 := fact457 q
  have f8 := fact458 q; have f9 := fact459 q; have f10 := fact460 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact452 h
  have f4 := fact463 h; have f5 := fact453 h; have f6 := fact464 n; have f7 := fact458 q
  have f8 := fact459 q; have f9 := fact460 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 2) : False := by
  have f0 := fact465 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact452 h
  have f4 := fact463 h; have f5 := fact453 h; have f6 := fact466 h; have f7 := fact467 n
  have f8 := fact457 q; have f9 := fact458 q; have f10 := fact459 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 3) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact452 h; have f3 := fact453 h
  have f4 := fact468 h; have f5 := fact469 n; have f6 := fact470 n; have f7 := fact457 q
  have f8 := fact458 q; have f9 := fact459 q; have f10 := fact460 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact465 h; have f1 := fact461 h; have f2 := fact450 h; have f3 := fact462 h
  have f4 := fact451 h; have f5 := fact471 h; have f6 := fact452 h; have f7 := fact463 h
  have f8 := fact472 h; have f9 := fact473 n; have f10 := fact455 n; have f11 := fact474 q
  have f12 := fact475 q; have f13 := fact476 q; have f14 := fact477 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 1) : False := by
  have f0 := fact472 h; have f1 := fact478 h; have f2 := fact464 n; have f3 := fact479 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact471 h; have f5 := fact452 h; have f6 := fact463 h; have f7 := fact453 h
  have f8 := fact472 h; have f9 := fact467 n; have f10 := fact480 n; have f11 := fact481 q
  have f12 := fact482 q; have f13 := fact483 q; have f14 := fact484 q; have f15 := fact476 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact453 h; have f7 := fact472 h
  have f8 := fact485 n; have f9 := fact486 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact465 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact471 h; have f5 := fact452 h; have f6 := fact463 h; have f7 := fact473 n
  have f8 := fact487 q; have f9 := fact488 q; have f10 := fact489 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 1) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact453 h; have f7 := fact464 n
  have f8 := fact490 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 2) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact467 n; have f7 := fact488 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact453 h; have f7 := fact472 h
  have f8 := fact485 n; have f9 := fact489 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 0) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact453 h; have f7 := fact473 n
  have f8 := fact491 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 1) : False := by
  have f0 := fact465 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact471 h; have f5 := fact452 h; have f6 := fact463 h; have f7 := fact464 n
  have f8 := fact492 q; have f9 := fact493 q; have f10 := fact494 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 2) : False := by
  have f0 := fact461 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact480 n; have f7 := fact495 q
  have f8 := fact493 q; have f9 := fact494 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 3) : False := by
  have f0 := fact465 h; have f1 := fact450 h; have f2 := fact462 h; have f3 := fact451 h
  have f4 := fact452 h; have f5 := fact463 h; have f6 := fact453 h; have f7 := fact485 n
  have f8 := fact491 q; have f9 := fact492 q; have f10 := fact494 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q n
    · exact cell_m11_0_1 h q n
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q n
    · exact cell_m11_1_1 h q n
    · exact cell_m11_1_2 h q n
    · exact cell_m11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q n
    · exact cell_m11_2_1 h q n
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q n
    · exact cell_m11_3_1 h q n
    · exact cell_m11_3_2 h q n
    · exact cell_m11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 0) : False := by
  have f0 := fact496 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact501 h; have f6 := fact502 h; have f7 := fact503 h
  have f8 := fact504 n; have f9 := fact505 n; have f10 := fact506 q; have f11 := fact507 q
  have f12 := fact508 q; have f13 := fact509 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact499 h; have f3 := fact500 h
  have f4 := fact501 h; have f5 := fact511 n; have f6 := fact507 q; have f7 := fact508 q
  have f8 := fact509 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 2) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact499 h; have f3 := fact500 h
  have f4 := fact501 h; have f5 := fact512 n; have f6 := fact506 q; have f7 := fact507 q
  have f8 := fact508 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 3) : False := by
  have f0 := fact510 h; have f1 := fact498 h; have f2 := fact499 h; have f3 := fact500 h
  have f4 := fact513 n; have f5 := fact506 q; have f6 := fact509 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact514 h; have f1 := fact496 h; have f2 := fact510 h; have f3 := fact497 h
  have f4 := fact499 h; have f5 := fact500 h; have f6 := fact501 h; have f7 := fact515 h
  have f8 := fact516 n; have f9 := fact504 n; have f10 := fact517 q; have f11 := fact518 q
  have f12 := fact519 q; have f13 := fact520 q; have f14 := fact521 q; have f15 := fact522 q
  have f16 := fact523 q; have f17 := fact524 q; have f18 := fact525 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact515 h; have f1 := fact526 h; have f2 := fact511 n; have f3 := fact527 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact514 h; have f1 := fact496 h; have f2 := fact528 h; have f3 := fact510 h
  have f4 := fact497 h; have f5 := fact529 h; have f6 := fact499 h; have f7 := fact500 h
  have f8 := fact501 h; have f9 := fact515 h; have f10 := fact526 h; have f11 := fact512 n
  have f12 := fact530 n; have f13 := fact531 n; have f14 := fact517 q; have f15 := fact532 q
  have f16 := fact519 q; have f17 := fact520 q; have f18 := fact533 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact510 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact515 h; have f6 := fact534 h; have f7 := fact535 n
  have f8 := fact536 q; have f9 := fact527 q; have f10 := fact521 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact497 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact516 n; have f6 := fact537 q; have f7 := fact538 q
  have f8 := fact539 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 1) : False := by
  have f0 := fact496 h; have f1 := fact497 h; have f2 := fact499 h; have f3 := fact501 h
  have f4 := fact511 n; have f5 := fact540 q; have f6 := fact538 q; have f7 := fact539 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 2) : False := by
  have f0 := fact510 h; have f1 := fact497 h; have f2 := fact498 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact512 n; have f6 := fact538 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact499 h; have f3 := fact500 h
  have f4 := fact501 h; have f5 := fact535 n; have f6 := fact537 q; have f7 := fact540 q
  have f8 := fact539 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 0) : False := by
  have f0 := fact496 h; have f1 := fact497 h; have f2 := fact499 h; have f3 := fact501 h
  have f4 := fact516 n; have f5 := fact541 q; have f6 := fact542 q; have f7 := fact543 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 1) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact497 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact511 n; have f6 := fact544 q; have f7 := fact542 q
  have f8 := fact543 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 2) : False := by
  have f0 := fact514 h; have f1 := fact496 h; have f2 := fact528 h; have f3 := fact510 h
  have f4 := fact529 h; have f5 := fact499 h; have f6 := fact500 h; have f7 := fact526 h
  have f8 := fact512 n; have f9 := fact531 n; have f10 := fact545 q; have f11 := fact542 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 3) : False := by
  have f0 := fact496 h; have f1 := fact510 h; have f2 := fact497 h; have f3 := fact499 h
  have f4 := fact500 h; have f5 := fact501 h; have f6 := fact535 n; have f7 := fact541 q
  have f8 := fact544 q; have f9 := fact543 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q n
    · exact cell_m12_0_1 h q n
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q n
    · exact cell_m12_1_1 h q n
    · exact cell_m12_1_2 h q n
    · exact cell_m12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q n
    · exact cell_m12_2_1 h q n
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q n
    · exact cell_m12_3_1 h q n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q n

/-- **The pieces of the short L entry of sign `+` lie in the Q slot** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true true := by
  intro r prev par sec h sign m lat i hc
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact case_p00 ⟨h,m,lat⟩ i hc
  · exact case_p01 ⟨h,m,lat⟩ i hc
  · exact case_p02 ⟨h,m,lat⟩ i hc
  · exact case_p10 ⟨h,m,lat⟩ i hc
  · exact case_p11 ⟨h,m,lat⟩ i hc
  · exact case_p12 ⟨h,m,lat⟩ i hc
  · exact case_m00 ⟨h,m,lat⟩ i hc
  · exact case_m01 ⟨h,m,lat⟩ i hc
  · exact case_m02 ⟨h,m,lat⟩ i hc
  · exact case_m10 ⟨h,m,lat⟩ i hc
  · exact case_m11 ⟨h,m,lat⟩ i hc
  · exact case_m12 ⟨h,m,lat⟩ i hc

end FLatticePaper.Tiles.LSlotTestsOnePlus
