import FLatticePaper.Tiles.LSlotFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `-` at a `2` exit against the faces of
the Q slot it replaces (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LSlotTestsTwoMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LSlotFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r false prev (decide (orientation false prev ≠ 1)) false i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape r false prev (decide (orientation false prev ≠ 1)) false 4).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 5, (shape r false prev (decide (orientation false prev ≠ 1)) false i.val).lattice r (orientation false prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 5) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 5) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) false i.val).line r par sec j).valid := by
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
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact5 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact10 {r : Register} (b0 : Frame r 1 false 0) :
    1 - r.T - r.S + r.M < r.X ∨ r.X < 1 - r.T - r.S + r.M ∨ r.Y ≤ 2 * (r.S + r.T) - 1 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact12 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact13 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact14 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact15 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact17 {r : Register} (b0 : No r 1 false 0 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact18 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact20 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact23 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact24 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + 1 - r.T - 1 < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 4

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact31 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact34 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact35 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 1) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact40 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (2 * r.T + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact47 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + 1 + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact48 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact49 {r : Register} (b0 : Yes r 1 false 0 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact50 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact51 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact52 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact53 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact54 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact57 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact60 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact61 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact63 {r : Register} (b0 : No r 1 false 1 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact65 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact66 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact69 {r : Register} (b0 : Frame r 1 false 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact70 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact71 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (r.M - r.S - r.T) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 3

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 4

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact76 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact77 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact78 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact81 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact82 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact90 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact92 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact93 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact95 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 < r.Y - (r.M + 1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact96 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact97 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact98 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact99 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact101 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact104 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact105 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact106 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact107 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact108 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact109 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact110 {r : Register} (b0 : No r 1 false 2 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact111 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact113 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact114 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact115 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (r.M - r.S - r.T) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact117 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 3

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 4

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact121 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact122 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact123 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact126 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact133 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact134 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact135 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact136 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact137 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Yes r 1 false 2 3) :
    -1 < r.Y - (r.M + 1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact139 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact140 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact141 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact142 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact143 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact144 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact146 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact147 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact148 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact149 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact150 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact151 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 1 0

private theorem fact152 {r : Register} (b0 : Frame r 1 true 0) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact153 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact154 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact155 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact156 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact157 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact158 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact160 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact161 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact162 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 1) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact166 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact167 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact168 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact169 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact170 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact171 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact173 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact174 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact175 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 1) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 1

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 2

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact185 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact186 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact188 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact189 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact190 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact191 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact192 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact193 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact194 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact196 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact197 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact198 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact199 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 1 0

private theorem fact200 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact202 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact203 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact205 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact206 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact207 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact208 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact209 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact210 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 2

private theorem fact212 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact213 {r : Register} (b0 : Yes r 1 true 1 1) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact214 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact216 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact217 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact218 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact219 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact226 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact227 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact230 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact231 {r : Register} (b0 : Yes r 1 true 1 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact232 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact233 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact234 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact235 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact236 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact237 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact238 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact239 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact240 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact241 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact242 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact243 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact244 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact245 {r : Register} (b0 : Frame r 1 true 2) :
    0 < r.X - (1 - r.T - r.S + r.M) + r.n ∨ r.X - (1 - r.T - r.S + r.M) + r.n < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact246 {r : Register} (b0 : Frame r 1 true 2) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact247 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact248 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact249 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact250 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.S - r.T) + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact251 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact253 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact254 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact255 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact258 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact259 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact260 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact261 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact262 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - (r.M - r.S - r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact263 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact264 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact265 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact266 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact267 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) < -1 ∨ r.Y - (r.M - 1) + 2 * r.d < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact268 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact270 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact271 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact274 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact275 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact276 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact277 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact278 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact279 {r : Register} (b0 : Yes r 1 true 2 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact280 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact281 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact282 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact283 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact284 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact285 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact287 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact288 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact289 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact290 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact291 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + 2 * r.n) < 1 ∨ r.S + r.T < r.X - r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact292 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact293 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact294 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact295 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact296 {r : Register} (b0 : Frame r (-1) false 0) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact297 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact298 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact299 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact300 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact301 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact302 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact303 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact304 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) + 2 * r.n ∨ 0 < r.X - r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact306 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact309 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact310 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact311 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 4 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact313 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact314 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact316 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact317 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact320 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact325 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact326 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact327 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact328 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact329 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact330 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact331 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact333 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact334 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact335 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact336 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact337 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact338 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 1

private theorem fact339 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact340 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact341 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact343 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact344 {r : Register} (b0 : Frame r (-1) false 1) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact345 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact346 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact347 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact349 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact350 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact355 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact356 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact357 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact358 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact360 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact362 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact365 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact366 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact367 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact370 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact371 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact372 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact373 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact374 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact375 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact376 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact377 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact379 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact380 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact381 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact382 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact383 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 1

private theorem fact384 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact385 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact386 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact387 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact388 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact389 {r : Register} (b0 : Frame r (-1) false 2) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact390 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact391 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact392 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact394 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact395 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact396 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact397 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact399 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact400 {r : Register} (b0 : Yes r (-1) false 2 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact401 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact403 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact405 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact406 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact408 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact409 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact413 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact414 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact415 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact416 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact417 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact418 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact419 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact420 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact421 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact422 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact424 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact425 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact426 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact427 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact428 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact429 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T - (r.X - r.T + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact430 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact431 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact432 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact433 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact434 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact435 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact436 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact437 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -3 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 3 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact439 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact440 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 4 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 3 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 2 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 1 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact445 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact446 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + -1 - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact447 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 - r.Y := by
  normalize_fact b0 5

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 3 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact451 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact453 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact454 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact455 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact457 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact458 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact461 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact462 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact464 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact465 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact467 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact468 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact469 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact470 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact471 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact472 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact476 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact477 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact478 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact479 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact480 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T - (r.X - r.T + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact481 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact482 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact483 {r : Register} (b0 : Frame r (-1) true 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact484 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact485 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact486 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact487 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact490 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact491 {r : Register} (b0 : Frame r (-1) true 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact492 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + -1 - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact493 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 - r.Y := by
  normalize_fact b0 5

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact495 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact496 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact497 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact498 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact501 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact502 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact503 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact504 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact508 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact509 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact510 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact511 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact512 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact513 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact514 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact515 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact516 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact517 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact518 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact519 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact521 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact522 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact523 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact524 {r : Register} (b0 : Frame r (-1) true 2) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact525 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T - (r.X - r.T + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact526 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T - (r.X - r.T + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact527 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact529 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact530 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact531 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact534 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 2 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n)) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.d + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact536 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact537 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 - r.Y) := by
  normalize_fact b0 5

private theorem fact538 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -2 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact539 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ∨ r.n + r.d + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact542 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact545 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact546 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact547 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact548 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact549 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact550 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact551 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n; have f6 := fact6 q; have f7 := fact7 q; have f8 := fact8 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact9 h
  have f5 := fact10 h; have f6 := fact11 h; have f7 := fact12 n; have f8 := fact13 n
  have f9 := fact6 q; have f10 := fact14 q; have f11 := fact7 q; have f12 := fact8 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 2) : False := by
  have f0 := fact15 h; have f1 := fact16 h; have f2 := fact17 n; have f3 := fact14 q
  have f4 := fact7 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact18 n; have f6 := fact8 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact4 h; have f1 := fact19 h; have f2 := fact5 n; have f3 := fact20 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact21 h; have f1 := fact22 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact15 h; have f5 := fact23 h; have f6 := fact3 h; have f7 := fact9 h
  have f8 := fact16 h; have f9 := fact4 h; have f10 := fact19 h; have f11 := fact24 n
  have f12 := fact12 n; have f13 := fact20 q; have f14 := fact25 q; have f15 := fact26 q
  have f16 := fact27 q; have f17 := fact28 q; have f18 := fact29 q; have f19 := fact30 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact15 h; have f2 := fact3 h; have f3 := fact9 h
  have f4 := fact16 h; have f5 := fact4 h; have f6 := fact31 n; have f7 := fact20 q
  have f8 := fact32 q; have f9 := fact33 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact16 h; have f6 := fact4 h; have f7 := fact19 h
  have f8 := fact18 n; have f9 := fact34 n; have f10 := fact35 n; have f11 := fact36 q
  have f12 := fact32 q; have f13 := fact37 q; have f14 := fact29 q; have f15 := fact30 q
  have f16 := fact38 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact5 n; have f6 := fact39 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 1) : False := by
  have f0 := fact1 h; have f1 := fact40 h; have f2 := fact3 h; have f3 := fact16 h
  have f4 := fact24 n; have f5 := fact41 q; have f6 := fact42 q; have f7 := fact43 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact31 n; have f6 := fact42 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact18 n; have f6 := fact43 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 0) : False := by
  have f0 := fact1 h; have f1 := fact40 h; have f2 := fact3 h; have f3 := fact16 h
  have f4 := fact5 n; have f5 := fact44 q; have f6 := fact45 q; have f7 := fact46 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact15 h; have f3 := fact3 h
  have f4 := fact16 h; have f5 := fact24 n; have f6 := fact47 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact31 n; have f6 := fact45 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact48 h
  have f4 := fact3 h; have f5 := fact9 h; have f6 := fact19 h; have f7 := fact35 n
  have f8 := fact49 q; have f9 := fact45 q; have f10 := fact46 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 0 := by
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
  have f0 := fact50 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact56 h; have f7 := fact57 n
  have f8 := fact58 q; have f9 := fact59 q; have f10 := fact60 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact54 h; have f3 := fact55 h
  have f4 := fact61 n; have f5 := fact62 q; have f6 := fact59 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 2) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact54 h; have f3 := fact55 h
  have f4 := fact63 n; have f5 := fact62 q; have f6 := fact59 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 3) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact65 n; have f7 := fact60 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact56 h; have f1 := fact66 h; have f2 := fact57 n; have f3 := fact67 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 1) : False := by
  have f0 := fact68 h; have f1 := fact64 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact69 h; have f7 := fact70 h
  have f8 := fact54 h; have f9 := fact55 h; have f10 := fact56 h; have f11 := fact66 h
  have f12 := fact71 n; have f13 := fact72 n; have f14 := fact61 n; have f15 := fact73 q
  have f16 := fact74 q; have f17 := fact75 q; have f18 := fact76 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact70 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact77 h; have f7 := fact56 h
  have f8 := fact78 n; have f9 := fact67 q; have f10 := fact79 q; have f11 := fact80 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact68 h; have f1 := fact64 h; have f2 := fact51 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact70 h; have f6 := fact54 h; have f7 := fact55 h
  have f8 := fact56 h; have f9 := fact66 h; have f10 := fact65 n; have f11 := fact81 n
  have f12 := fact82 n; have f13 := fact83 q; have f14 := fact73 q; have f15 := fact76 q
  have f16 := fact84 q; have f17 := fact85 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 0) : False := by
  have f0 := fact50 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact57 n; have f7 := fact86 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 1) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact70 h; have f5 := fact54 h; have f6 := fact55 h; have f7 := fact71 n
  have f8 := fact87 q; have f9 := fact88 q; have f10 := fact89 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact50 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact56 h; have f7 := fact78 n
  have f8 := fact88 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 3) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact65 n; have f7 := fact89 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 0) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact90 h; have f7 := fact57 n
  have f8 := fact91 q; have f9 := fact92 q; have f10 := fact93 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 1) : False := by
  have f0 := fact64 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact71 n; have f7 := fact94 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 2) : False := by
  have f0 := fact50 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact56 h; have f7 := fact78 n
  have f8 := fact92 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 3) : False := by
  have f0 := fact50 h; have f1 := fact51 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact77 h; have f7 := fact90 h
  have f8 := fact82 n; have f9 := fact95 q; have f10 := fact92 q; have f11 := fact93 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 1 := by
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
  have f0 := fact96 h; have f1 := fact97 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact100 h; have f5 := fact101 n; have f6 := fact102 q; have f7 := fact103 q
  have f8 := fact104 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  have f0 := fact105 h; have f1 := fact106 h; have f2 := fact99 h; have f3 := fact107 n
  have f4 := fact108 q; have f5 := fact103 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 2) : False := by
  have f0 := fact109 h; have f1 := fact106 h; have f2 := fact110 n; have f3 := fact108 q
  have f4 := fact103 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact105 h; have f3 := fact106 h
  have f4 := fact99 h; have f5 := fact111 n; have f6 := fact104 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact100 h; have f1 := fact112 h; have f2 := fact101 n; have f3 := fact113 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact96 h; have f1 := fact109 h; have f2 := fact97 h; have f3 := fact98 h
  have f4 := fact114 h; have f5 := fact106 h; have f6 := fact99 h; have f7 := fact100 h
  have f8 := fact112 h; have f9 := fact115 n; have f10 := fact116 n; have f11 := fact107 n
  have f12 := fact117 q; have f13 := fact118 q; have f14 := fact119 q; have f15 := fact120 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact109 h; have f1 := fact97 h; have f2 := fact106 h; have f3 := fact99 h
  have f4 := fact121 h; have f5 := fact100 h; have f6 := fact122 n; have f7 := fact113 q
  have f8 := fact123 q; have f9 := fact124 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact96 h; have f1 := fact109 h; have f2 := fact97 h; have f3 := fact98 h
  have f4 := fact106 h; have f5 := fact99 h; have f6 := fact100 h; have f7 := fact112 h
  have f8 := fact111 n; have f9 := fact125 n; have f10 := fact126 n; have f11 := fact127 q
  have f12 := fact117 q; have f13 := fact120 q; have f14 := fact128 q; have f15 := fact129 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact105 h; have f3 := fact106 h
  have f4 := fact99 h; have f5 := fact101 n; have f6 := fact130 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact98 h; have f1 := fact105 h; have f2 := fact106 h; have f3 := fact99 h
  have f4 := fact115 n; have f5 := fact131 q; have f6 := fact132 q; have f7 := fact133 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact96 h; have f1 := fact97 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact100 h; have f5 := fact122 n; have f6 := fact132 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact105 h; have f3 := fact106 h
  have f4 := fact99 h; have f5 := fact111 n; have f6 := fact133 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 0) : False := by
  have f0 := fact98 h; have f1 := fact105 h; have f2 := fact106 h; have f3 := fact99 h
  have f4 := fact101 n; have f5 := fact134 q; have f6 := fact135 q; have f7 := fact136 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 1) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact105 h; have f3 := fact106 h
  have f4 := fact99 h; have f5 := fact115 n; have f6 := fact137 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 2) : False := by
  have f0 := fact96 h; have f1 := fact97 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact100 h; have f5 := fact122 n; have f6 := fact135 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 3) : False := by
  have f0 := fact96 h; have f1 := fact109 h; have f2 := fact97 h; have f3 := fact106 h
  have f4 := fact99 h; have f5 := fact112 h; have f6 := fact126 n; have f7 := fact138 q
  have f8 := fact136 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 2 := by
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
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact144 n; have f6 := fact145 q; have f7 := fact146 q
  have f8 := fact147 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact140 h; have f1 := fact148 h; have f2 := fact141 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact152 h; have f7 := fact153 n
  have f8 := fact154 n; have f9 := fact155 q; have f10 := fact146 q; have f11 := fact147 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 2) : False := by
  have f0 := fact140 h; have f1 := fact148 h; have f2 := fact149 h; have f3 := fact150 h
  have f4 := fact151 h; have f5 := fact156 n; have f6 := fact157 n; have f7 := fact155 q
  have f8 := fact146 q; have f9 := fact147 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 3) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact158 n; have f6 := fact147 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact143 h; have f1 := fact159 h; have f2 := fact144 n; have f3 := fact160 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact161 h; have f1 := fact139 h; have f2 := fact140 h; have f3 := fact148 h
  have f4 := fact141 h; have f5 := fact142 h; have f6 := fact149 h; have f7 := fact150 h
  have f8 := fact143 h; have f9 := fact162 n; have f10 := fact153 n; have f11 := fact163 q
  have f12 := fact164 q; have f13 := fact165 q; have f14 := fact166 q; have f15 := fact167 q
  have f16 := fact168 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact139 h; have f1 := fact148 h; have f2 := fact142 h; have f3 := fact149 h
  have f4 := fact150 h; have f5 := fact143 h; have f6 := fact169 h; have f7 := fact170 n
  have f8 := fact160 q; have f9 := fact171 q; have f10 := fact172 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact161 h; have f1 := fact173 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact148 h; have f5 := fact141 h; have f6 := fact174 h; have f7 := fact142 h
  have f8 := fact149 h; have f9 := fact150 h; have f10 := fact143 h; have f11 := fact158 n
  have f12 := fact175 n; have f13 := fact176 q; have f14 := fact171 q; have f15 := fact177 q
  have f16 := fact178 q; have f17 := fact163 q; have f18 := fact166 q; have f19 := fact168 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact144 n; have f6 := fact179 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 1) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact162 n; have f6 := fact180 q; have f7 := fact181 q
  have f8 := fact182 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact170 n; have f6 := fact181 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 3) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact158 n; have f6 := fact182 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 0) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact144 n; have f6 := fact183 q; have f7 := fact184 q
  have f8 := fact185 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 1) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact148 h; have f3 := fact142 h
  have f4 := fact150 h; have f5 := fact162 n; have f6 := fact186 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 2) : False := by
  have f0 := fact139 h; have f1 := fact140 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact170 n; have f6 := fact184 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 3) : False := by
  have f0 := fact140 h; have f1 := fact148 h; have f2 := fact149 h; have f3 := fact150 h
  have f4 := fact175 n; have f5 := fact183 q; have f6 := fact184 q; have f7 := fact185 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 0 := by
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
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact193 h; have f7 := fact194 n
  have f8 := fact195 q; have f9 := fact196 q; have f10 := fact197 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact188 h; have f1 := fact190 h; have f2 := fact191 h; have f3 := fact198 h
  have f4 := fact199 h; have f5 := fact200 h; have f6 := fact201 n; have f7 := fact202 n
  have f8 := fact203 q; have f9 := fact196 q; have f10 := fact197 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 2) : False := by
  have f0 := fact188 h; have f1 := fact190 h; have f2 := fact191 h; have f3 := fact198 h
  have f4 := fact199 h; have f5 := fact204 n; have f6 := fact205 n; have f7 := fact203 q
  have f8 := fact196 q; have f9 := fact197 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 3) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact207 n; have f7 := fact197 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact193 h; have f1 := fact208 h; have f2 := fact194 n; have f3 := fact209 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 1) : False := by
  have f0 := fact206 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact198 h
  have f8 := fact193 h; have f9 := fact210 n; have f10 := fact201 n; have f11 := fact211 q
  have f12 := fact212 q; have f13 := fact213 q; have f14 := fact214 q; have f15 := fact215 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact198 h; have f7 := fact193 h
  have f8 := fact216 n; have f9 := fact217 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact218 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact198 h
  have f8 := fact193 h; have f9 := fact207 n; have f10 := fact219 n; have f11 := fact220 q
  have f12 := fact211 q; have f13 := fact221 q; have f14 := fact214 q; have f15 := fact215 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 0) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact194 n; have f7 := fact222 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 1) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact218 h; have f5 := fact191 h; have f6 := fact192 h; have f7 := fact210 n
  have f8 := fact223 q; have f9 := fact224 q; have f10 := fact225 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact193 h; have f7 := fact216 n
  have f8 := fact224 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 3) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact207 n; have f7 := fact225 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 0) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact226 h; have f7 := fact194 n
  have f8 := fact227 q; have f9 := fact228 q; have f10 := fact229 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 1) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact210 n; have f7 := fact230 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 2) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact193 h; have f7 := fact216 n
  have f8 := fact228 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 3) : False := by
  have f0 := fact188 h; have f1 := fact190 h; have f2 := fact191 h; have f3 := fact198 h
  have f4 := fact226 h; have f5 := fact219 n; have f6 := fact231 q; have f7 := fact228 q
  have f8 := fact229 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 1 := by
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
  have f0 := fact232 h; have f1 := fact233 h; have f2 := fact234 h; have f3 := fact235 h
  have f4 := fact236 h; have f5 := fact237 n; have f6 := fact238 q; have f7 := fact239 q
  have f8 := fact240 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact241 h; have f1 := fact234 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact244 h; have f6 := fact245 h; have f7 := fact246 h
  have f8 := fact247 n; have f9 := fact248 n; have f10 := fact238 q; have f11 := fact249 q
  have f12 := fact239 q; have f13 := fact240 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 2) : False := by
  have f0 := fact233 h; have f1 := fact242 h; have f2 := fact243 h; have f3 := fact235 h
  have f4 := fact250 n; have f5 := fact249 q; have f6 := fact239 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact251 n; have f6 := fact240 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact236 h; have f1 := fact252 h; have f2 := fact237 n; have f3 := fact253 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact232 h; have f1 := fact241 h; have f2 := fact233 h; have f3 := fact234 h
  have f4 := fact243 h; have f5 := fact235 h; have f6 := fact244 h; have f7 := fact236 h
  have f8 := fact254 n; have f9 := fact247 n; have f10 := fact255 q; have f11 := fact256 q
  have f12 := fact257 q; have f13 := fact258 q; have f14 := fact259 q; have f15 := fact260 q
  have f16 := fact261 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact241 h; have f1 := fact233 h; have f2 := fact243 h; have f3 := fact235 h
  have f4 := fact244 h; have f5 := fact236 h; have f6 := fact262 n; have f7 := fact253 q
  have f8 := fact263 q; have f9 := fact264 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact232 h; have f1 := fact265 h; have f2 := fact241 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact266 h; have f6 := fact243 h; have f7 := fact235 h
  have f8 := fact236 h; have f9 := fact252 h; have f10 := fact251 n; have f11 := fact267 n
  have f12 := fact268 n; have f13 := fact269 q; have f14 := fact255 q; have f15 := fact258 q
  have f16 := fact261 q; have f17 := fact270 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact237 n; have f6 := fact271 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 1) : False := by
  have f0 := fact241 h; have f1 := fact233 h; have f2 := fact234 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact254 n; have f6 := fact272 q; have f7 := fact273 q
  have f8 := fact274 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  have f0 := fact232 h; have f1 := fact233 h; have f2 := fact234 h; have f3 := fact235 h
  have f4 := fact236 h; have f5 := fact262 n; have f6 := fact273 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact251 n; have f6 := fact274 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 0) : False := by
  have f0 := fact241 h; have f1 := fact233 h; have f2 := fact234 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact237 n; have f6 := fact275 q; have f7 := fact276 q
  have f8 := fact277 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 1) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact235 h; have f5 := fact254 n; have f6 := fact278 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 2) : False := by
  have f0 := fact232 h; have f1 := fact233 h; have f2 := fact234 h; have f3 := fact235 h
  have f4 := fact236 h; have f5 := fact262 n; have f6 := fact276 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 3) : False := by
  have f0 := fact232 h; have f1 := fact241 h; have f2 := fact234 h; have f3 := fact266 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact252 h; have f7 := fact268 n
  have f8 := fact279 q; have f9 := fact276 q; have f10 := fact277 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 2 := by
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
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact283 h
  have f4 := fact284 h; have f5 := fact285 n; have f6 := fact286 q; have f7 := fact287 q
  have f8 := fact288 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact289 h; have f1 := fact283 h; have f2 := fact290 h; have f3 := fact291 n
  have f4 := fact292 q; have f5 := fact288 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 2) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact283 h
  have f4 := fact290 h; have f5 := fact294 n; have f6 := fact287 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 3) : False := by
  have f0 := fact281 h; have f1 := fact293 h; have f2 := fact295 h; have f3 := fact290 h
  have f4 := fact296 h; have f5 := fact297 n; have f6 := fact298 n; have f7 := fact292 q
  have f8 := fact287 q; have f9 := fact288 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact284 h; have f1 := fact299 h; have f2 := fact285 n; have f3 := fact300 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact301 h; have f1 := fact302 h; have f2 := fact280 h; have f3 := fact281 h
  have f4 := fact293 h; have f5 := fact282 h; have f6 := fact283 h; have f7 := fact290 h
  have f8 := fact284 h; have f9 := fact299 h; have f10 := fact303 n; have f11 := fact304 n
  have f12 := fact291 n; have f13 := fact305 q; have f14 := fact306 q; have f15 := fact307 q
  have f16 := fact308 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact295 h; have f6 := fact290 h; have f7 := fact284 h
  have f8 := fact294 n; have f9 := fact309 n; have f10 := fact310 q; have f11 := fact311 q
  have f12 := fact312 q; have f13 := fact305 q; have f14 := fact307 q; have f15 := fact313 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact280 h; have f1 := fact293 h; have f2 := fact283 h; have f3 := fact295 h
  have f4 := fact290 h; have f5 := fact284 h; have f6 := fact314 n; have f7 := fact300 q
  have f8 := fact311 q; have f9 := fact315 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact283 h
  have f4 := fact290 h; have f5 := fact285 n; have f6 := fact316 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 1) : False := by
  have f0 := fact281 h; have f1 := fact289 h; have f2 := fact283 h; have f3 := fact290 h
  have f4 := fact303 n; have f5 := fact317 q; have f6 := fact318 q; have f7 := fact319 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 2) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact283 h
  have f4 := fact290 h; have f5 := fact294 n; have f6 := fact318 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact283 h
  have f4 := fact284 h; have f5 := fact314 n; have f6 := fact319 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 0) : False := by
  have f0 := fact281 h; have f1 := fact289 h; have f2 := fact283 h; have f3 := fact290 h
  have f4 := fact285 n; have f5 := fact320 q; have f6 := fact321 q; have f7 := fact322 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 1) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact283 h
  have f4 := fact290 h; have f5 := fact303 n; have f6 := fact323 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 2) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact293 h; have f3 := fact283 h
  have f4 := fact295 h; have f5 := fact290 h; have f6 := fact324 h; have f7 := fact309 n
  have f8 := fact325 q; have f9 := fact321 q; have f10 := fact322 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 3) : False := by
  have f0 := fact280 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact283 h
  have f4 := fact284 h; have f5 := fact314 n; have f6 := fact322 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 0 := by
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
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact332 h; have f7 := fact333 n
  have f8 := fact334 q; have f9 := fact335 q; have f10 := fact336 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact328 h; have f1 := fact329 h; have f2 := fact331 h; have f3 := fact337 h
  have f4 := fact338 h; have f5 := fact339 n; have f6 := fact340 n; have f7 := fact341 q
  have f8 := fact335 q; have f9 := fact336 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 2) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact343 n; have f7 := fact335 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 3) : False := by
  have f0 := fact328 h; have f1 := fact329 h; have f2 := fact331 h; have f3 := fact337 h
  have f4 := fact344 h; have f5 := fact345 n; have f6 := fact346 n; have f7 := fact341 q
  have f8 := fact335 q; have f9 := fact336 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact332 h; have f1 := fact347 h; have f2 := fact333 n; have f3 := fact348 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 1) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact349 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact337 h; have f7 := fact332 h
  have f8 := fact350 n; have f9 := fact339 n; have f10 := fact351 q; have f11 := fact352 q
  have f12 := fact353 q; have f13 := fact354 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact342 h; have f1 := fact355 h; have f2 := fact326 h; have f3 := fact327 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact349 h; have f7 := fact330 h
  have f8 := fact331 h; have f9 := fact337 h; have f10 := fact332 h; have f11 := fact343 n
  have f12 := fact356 n; have f13 := fact357 q; have f14 := fact358 q; have f15 := fact359 q
  have f16 := fact351 q; have f17 := fact352 q; have f18 := fact353 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact349 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact337 h; have f7 := fact332 h
  have f8 := fact360 n; have f9 := fact348 q; have f10 := fact361 q; have f11 := fact362 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 0) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact333 n; have f7 := fact363 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 1) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact349 h; have f5 := fact330 h; have f6 := fact331 h; have f7 := fact350 n
  have f8 := fact364 q; have f9 := fact365 q; have f10 := fact366 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 2) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact343 n; have f7 := fact365 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact332 h; have f7 := fact360 n
  have f8 := fact366 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 0) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact349 h; have f5 := fact330 h; have f6 := fact331 h; have f7 := fact333 n
  have f8 := fact367 q; have f9 := fact368 q; have f10 := fact369 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 1) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact350 n; have f7 := fact370 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 2) : False := by
  have f0 := fact342 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact356 n; have f7 := fact367 q
  have f8 := fact368 q; have f9 := fact369 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 3) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact330 h; have f5 := fact331 h; have f6 := fact332 h; have f7 := fact360 n
  have f8 := fact369 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 1 := by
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
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact376 n; have f6 := fact377 q; have f7 := fact378 q
  have f8 := fact379 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact380 h; have f1 := fact373 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact384 n; have f6 := fact385 n; have f7 := fact386 q
  have f8 := fact378 q; have f9 := fact379 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 2) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact387 h; have f3 := fact381 h
  have f4 := fact374 h; have f5 := fact388 n; have f6 := fact378 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 3) : False := by
  have f0 := fact380 h; have f1 := fact373 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact389 h; have f5 := fact390 n; have f6 := fact391 n; have f7 := fact386 q
  have f8 := fact378 q; have f9 := fact379 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact375 h; have f1 := fact392 h; have f2 := fact376 n; have f3 := fact393 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact371 h; have f1 := fact380 h; have f2 := fact372 h; have f3 := fact394 h
  have f4 := fact381 h; have f5 := fact374 h; have f6 := fact382 h; have f7 := fact395 h
  have f8 := fact375 h; have f9 := fact396 n; have f10 := fact384 n; have f11 := fact397 q
  have f12 := fact398 q; have f13 := fact399 q; have f14 := fact400 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact371 h; have f1 := fact380 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact387 h; have f5 := fact381 h; have f6 := fact374 h; have f7 := fact382 h
  have f8 := fact395 h; have f9 := fact375 h; have f10 := fact388 n; have f11 := fact401 n
  have f12 := fact402 q; have f13 := fact403 q; have f14 := fact404 q; have f15 := fact397 q
  have f16 := fact398 q; have f17 := fact399 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact380 h; have f1 := fact372 h; have f2 := fact381 h; have f3 := fact374 h
  have f4 := fact382 h; have f5 := fact375 h; have f6 := fact405 n; have f7 := fact393 q
  have f8 := fact403 q; have f9 := fact406 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact387 h; have f3 := fact381 h
  have f4 := fact374 h; have f5 := fact376 n; have f6 := fact407 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 1) : False := by
  have f0 := fact373 h; have f1 := fact387 h; have f2 := fact381 h; have f3 := fact374 h
  have f4 := fact396 n; have f5 := fact408 q; have f6 := fact409 q; have f7 := fact410 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 2) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact387 h; have f3 := fact381 h
  have f4 := fact374 h; have f5 := fact388 n; have f6 := fact409 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact405 n; have f6 := fact410 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 0) : False := by
  have f0 := fact373 h; have f1 := fact387 h; have f2 := fact381 h; have f3 := fact374 h
  have f4 := fact376 n; have f5 := fact411 q; have f6 := fact412 q; have f7 := fact413 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 1) : False := by
  have f0 := fact372 h; have f1 := fact373 h; have f2 := fact387 h; have f3 := fact381 h
  have f4 := fact374 h; have f5 := fact396 n; have f6 := fact414 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 2) : False := by
  have f0 := fact380 h; have f1 := fact373 h; have f2 := fact381 h; have f3 := fact401 n
  have f4 := fact411 q; have f5 := fact412 q; have f6 := fact413 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 3) : False := by
  have f0 := fact371 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact374 h
  have f4 := fact375 h; have f5 := fact405 n; have f6 := fact413 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 2 := by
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
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact420 n; have f6 := fact421 q; have f7 := fact422 q
  have f8 := fact423 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact424 h; have f1 := fact425 h; have f2 := fact426 n; have f3 := fact427 q
  have f4 := fact423 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 2) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact428 n; have f6 := fact422 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 3) : False := by
  have f0 := fact415 h; have f1 := fact424 h; have f2 := fact418 h; have f3 := fact425 h
  have f4 := fact429 n; have f5 := fact427 q; have f6 := fact423 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact419 h; have f1 := fact430 h; have f2 := fact420 n; have f3 := fact431 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact417 h
  have f4 := fact418 h; have f5 := fact425 h; have f6 := fact419 h; have f7 := fact430 h
  have f8 := fact432 n; have f9 := fact433 n; have f10 := fact426 n; have f11 := fact431 q
  have f12 := fact434 q; have f13 := fact435 q; have f14 := fact436 q; have f15 := fact437 q
  have f16 := fact438 q; have f17 := fact439 q; have f18 := fact440 q; have f19 := fact441 q
  have f20 := fact442 q; have f21 := fact443 q; have f22 := fact444 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact445 h; have f1 := fact415 h; have f2 := fact416 h; have f3 := fact424 h
  have f4 := fact417 h; have f5 := fact418 h; have f6 := fact425 h; have f7 := fact419 h
  have f8 := fact430 h; have f9 := fact428 n; have f10 := fact446 n; have f11 := fact447 n
  have f12 := fact448 q; have f13 := fact449 q; have f14 := fact450 q; have f15 := fact434 q
  have f16 := fact436 q; have f17 := fact438 q; have f18 := fact451 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact415 h; have f1 := fact424 h; have f2 := fact418 h; have f3 := fact452 h
  have f4 := fact425 h; have f5 := fact419 h; have f6 := fact453 h; have f7 := fact454 n
  have f8 := fact431 q; have f9 := fact455 q; have f10 := fact439 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact420 n; have f6 := fact456 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 1) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact432 n; have f6 := fact457 q; have f7 := fact458 q
  have f8 := fact459 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 2) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact428 n; have f6 := fact458 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact454 n; have f6 := fact459 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact420 n; have f6 := fact460 q; have f7 := fact461 q
  have f8 := fact462 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 1) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact424 h; have f3 := fact418 h
  have f4 := fact425 h; have f5 := fact432 n; have f6 := fact463 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 2) : False := by
  have f0 := fact445 h; have f1 := fact417 h; have f2 := fact430 h; have f3 := fact447 n
  have f4 := fact464 q; have f5 := fact461 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 3) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact454 n; have f6 := fact462 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 0 := by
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
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact472 n
  have f8 := fact473 q; have f9 := fact474 q; have f10 := fact475 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact469 h; have f3 := fact470 h
  have f4 := fact476 n; have f5 := fact477 q; have f6 := fact475 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 2) : False := by
  have f0 := fact478 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact479 n; have f7 := fact474 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 3) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact469 h; have f3 := fact470 h
  have f4 := fact480 n; have f5 := fact477 q; have f6 := fact475 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact471 h; have f1 := fact481 h; have f2 := fact472 n; have f3 := fact482 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 1) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact483 h; have f5 := fact484 h; have f6 := fact469 h; have f7 := fact470 h
  have f8 := fact471 h; have f9 := fact481 h; have f10 := fact485 n; have f11 := fact486 n
  have f12 := fact476 n; have f13 := fact487 q; have f14 := fact488 q; have f15 := fact489 q
  have f16 := fact490 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact491 h; have f1 := fact478 h; have f2 := fact465 h; have f3 := fact466 h
  have f4 := fact467 h; have f5 := fact468 h; have f6 := fact483 h; have f7 := fact484 h
  have f8 := fact469 h; have f9 := fact470 h; have f10 := fact471 h; have f11 := fact481 h
  have f12 := fact479 n; have f13 := fact492 n; have f14 := fact493 n; have f15 := fact494 q
  have f16 := fact487 q; have f17 := fact489 q; have f18 := fact495 q; have f19 := fact496 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact497 h; have f7 := fact471 h
  have f8 := fact498 n; have f9 := fact499 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact472 n; have f7 := fact500 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 1) : False := by
  have f0 := fact478 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact484 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact485 n
  have f8 := fact501 q; have f9 := fact502 q; have f10 := fact503 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 2) : False := by
  have f0 := fact478 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact479 n; have f7 := fact502 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact498 n
  have f8 := fact503 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 0) : False := by
  have f0 := fact478 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact484 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact472 n
  have f8 := fact504 q; have f9 := fact505 q; have f10 := fact506 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 1) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact485 n; have f7 := fact507 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 2) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact493 n; have f7 := fact504 q
  have f8 := fact505 q; have f9 := fact506 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 3) : False := by
  have f0 := fact465 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact498 n
  have f8 := fact506 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 1 := by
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
  have f0 := fact508 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact511 h
  have f4 := fact512 h; have f5 := fact513 n; have f6 := fact514 q; have f7 := fact515 q
  have f8 := fact516 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact517 h; have f1 := fact518 h; have f2 := fact519 n; have f3 := fact520 q
  have f4 := fact516 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 2) : False := by
  have f0 := fact509 h; have f1 := fact510 h; have f2 := fact521 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact522 n; have f6 := fact515 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 3) : False := by
  have f0 := fact517 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact523 h; have f6 := fact524 h; have f7 := fact525 n
  have f8 := fact526 n; have f9 := fact520 q; have f10 := fact515 q; have f11 := fact516 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact512 h; have f1 := fact527 h; have f2 := fact513 n; have f3 := fact528 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact508 h; have f1 := fact517 h; have f2 := fact509 h; have f3 := fact510 h
  have f4 := fact521 h; have f5 := fact518 h; have f6 := fact511 h; have f7 := fact529 h
  have f8 := fact512 h; have f9 := fact527 h; have f10 := fact530 n; have f11 := fact531 n
  have f12 := fact519 n; have f13 := fact532 q; have f14 := fact533 q; have f15 := fact534 q
  have f16 := fact535 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact508 h; have f1 := fact517 h; have f2 := fact509 h; have f3 := fact510 h
  have f4 := fact536 h; have f5 := fact518 h; have f6 := fact511 h; have f7 := fact523 h
  have f8 := fact512 h; have f9 := fact527 h; have f10 := fact522 n; have f11 := fact537 n
  have f12 := fact538 q; have f13 := fact539 q; have f14 := fact532 q; have f15 := fact534 q
  have f16 := fact540 q; have f17 := fact541 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact517 h; have f1 := fact509 h; have f2 := fact518 h; have f3 := fact511 h
  have f4 := fact523 h; have f5 := fact512 h; have f6 := fact542 n; have f7 := fact528 q
  have f8 := fact539 q; have f9 := fact541 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact509 h; have f1 := fact510 h; have f2 := fact521 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact513 n; have f6 := fact543 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 1) : False := by
  have f0 := fact517 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact530 n; have f6 := fact544 q; have f7 := fact545 q
  have f8 := fact546 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 2) : False := by
  have f0 := fact509 h; have f1 := fact510 h; have f2 := fact521 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact522 n; have f6 := fact545 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  have f0 := fact508 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact511 h
  have f4 := fact512 h; have f5 := fact542 n; have f6 := fact546 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 0) : False := by
  have f0 := fact517 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact513 n; have f6 := fact547 q; have f7 := fact548 q
  have f8 := fact549 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 1) : False := by
  have f0 := fact509 h; have f1 := fact510 h; have f2 := fact521 h; have f3 := fact518 h
  have f4 := fact511 h; have f5 := fact530 n; have f6 := fact550 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 2) : False := by
  have f0 := fact517 h; have f1 := fact510 h; have f2 := fact518 h; have f3 := fact523 h
  have f4 := fact537 n; have f5 := fact551 q; have f6 := fact548 q; have f7 := fact549 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 3) : False := by
  have f0 := fact508 h; have f1 := fact509 h; have f2 := fact510 h; have f3 := fact511 h
  have f4 := fact512 h; have f5 := fact542 n; have f6 := fact549 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 2 := by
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

/-- **The pieces of the short L entry of sign `-` lie in the Q slot** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false false := by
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

end FLatticePaper.Tiles.LSlotTestsTwoMinus
