import FLatticePaper.Tiles.LAltFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the elongated L entry of sign `+` at a `1` exit: a piece and the slot
translated by the alternate shift against the faces of the slot, and the slot and its alternate translate against the
faces of its standard translate (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LAltTestsOnePlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LAltFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r true prev (decide (orientation true prev ≠ 1)) true i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 7) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) true i.val).line r par sec j).valid := by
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
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact9 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact11 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact12 {r : Register} (b0 : Yes r 1 false 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact14 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact15 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact18 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact21 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact22 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact23 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact25 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact26 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact29 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact30 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n < 2 * r.S ∨ r.X - (r.T + -1 + (r.M - r.T)) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M - r.S + (r.S + r.T) < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact35 {r : Register} (b0 : Frame r 1 false 0) :
    r.T + r.n < r.X - (r.T + -1 + (r.M - r.T)) ∨ r.X - (r.T + -1 + (r.M - r.T)) < r.T + r.n ∨ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0 2

private theorem fact36 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact37 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact40 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact47 {r : Register} (b0 : Yes r 1 false 0 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact48 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact49 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact50 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact51 {r : Register} (b0 : Yes r 1 false 0 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact52 {r : Register} (b0 : Yes r 1 false 0 5) :
    -3 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact53 {r : Register} (b0 : Yes r 1 false 0 5) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact54 {r : Register} (b0 : Yes r 1 false 0 5) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M - r.S + (r.S + r.T) - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact55 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact56 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact57 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact58 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact59 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact61 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact62 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact63 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact64 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact65 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact69 {r : Register} (b0 : No r 1 false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact71 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact72 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact73 {r : Register} (b0 : No r 1 false 1 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact76 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact77 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact78 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact79 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact80 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 1) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact87 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact88 {r : Register} (b0 : No r 1 false 1 4 1) :
    2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact90 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 3) :
    1 < 2 * r.S - (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n)) ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.d ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact92 {r : Register} (b0 : Frame r 1 false 1) :
    r.T + r.n < r.X - (r.T + -1 + (r.M - r.T)) ∨ r.X - (r.T + -1 + (r.M - r.T)) < r.T + r.n ∨ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0 2

private theorem fact93 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 3) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d + (r.T + -1 + (r.M - r.T) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact95 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M - r.S + (r.S + r.T) < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact96 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S + (r.S + r.T)) := by
  normalize_fact b0 3 0

private theorem fact97 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact99 {r : Register} (b0 : No r 1 false 1 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M - r.S + (r.S + r.T)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Yes r 1 false 1 4) :
    1 < 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact101 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact102 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact104 {r : Register} (b0 : Yes r 1 false 1 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M - r.S + (r.S + r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact105 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact106 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact108 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact109 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact110 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact111 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact113 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact114 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact115 {r : Register} (b0 : No r 1 false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact116 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M ≤ r.S + r.X := by
  normalize_fact b0 2 0

private theorem fact117 {r : Register} (b0 : Yes r 1 false 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact118 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact119 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact120 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact121 {r : Register} (b0 : No r 1 false 2 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact122 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact123 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact124 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact125 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact126 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact127 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X - r.M < r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact130 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact133 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact134 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact135 {r : Register} (b0 : No r 1 false 2 4 1) :
    2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact136 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact137 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Yes r 1 false 2 3) :
    1 < 2 * r.S - (r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n)) ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.d ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact139 {r : Register} (b0 : Frame r 1 false 2) :
    r.T + r.n < r.X - (r.T + -1 + (r.M - r.T)) ∨ r.X - (r.T + -1 + (r.M - r.T)) < r.T + r.n ∨ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 3 3 0 0 2

private theorem fact140 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact141 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d + (r.T + -1 + (r.M - r.T) - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact142 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact143 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact144 {r : Register} (b0 : No r 1 false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact145 {r : Register} (b0 : No r 1 false 2 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M - r.S + (r.S + r.T)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact146 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact147 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact148 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact149 {r : Register} (b0 : Yes r 1 false 2 4) :
    1 < 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact150 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.M ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Yes r 1 false 2 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact152 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M - r.S + (r.S + r.T) < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact153 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact154 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact155 {r : Register} (b0 : Yes r 1 false 2 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M - r.S + (r.S + r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact156 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact157 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact158 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact159 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact160 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact161 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact162 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact166 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact167 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact168 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact169 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact170 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact171 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact172 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact174 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact175 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact176 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact177 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact178 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - r.M + r.n < 1 + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact185 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact186 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact187 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact188 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact189 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) < 2 * r.S ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact190 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact191 {r : Register} (b0 : Yes r 1 true 0 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact192 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact193 {r : Register} (b0 : No r 1 true 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact194 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact196 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact197 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact198 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact199 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact200 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X - (r.M - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact201 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S) + r.n < 1 + (r.S + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact202 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S) + r.n < r.S + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact203 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - (r.M - r.S + (r.S + r.T)) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact204 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d + r.Y < -1 := by
  normalize_fact b0 5

private theorem fact205 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact206 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact207 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact208 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact209 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact210 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact211 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact212 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact213 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact214 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact216 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact217 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact219 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (-r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact221 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact222 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact223 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact224 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact226 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact227 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact228 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact229 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact230 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact231 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact232 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact233 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact234 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - r.M + r.n < r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact235 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact236 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact237 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact238 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact239 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) < 2 * r.S ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact240 {r : Register} (b0 : Yes r 1 true 1 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact241 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact242 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact243 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact244 {r : Register} (b0 : No r 1 true 1 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact245 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact246 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact247 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact248 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact249 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact250 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact251 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X - (r.M - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact252 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M - r.S) + r.n < r.S + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact253 {r : Register} (b0 : Yes r 1 true 1 5) :
    -2 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact254 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d + r.Y < -1 := by
  normalize_fact b0 5

private theorem fact255 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact256 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M - r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact258 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact259 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact260 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact261 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact262 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact263 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact264 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact265 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact266 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact267 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact269 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact270 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact271 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact274 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact275 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact276 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact277 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X - (r.M - r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact278 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact279 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact280 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact281 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact282 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact283 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact284 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact285 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - r.M + (r.d + -r.n) < r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact286 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact287 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact288 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact289 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact290 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact291 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact292 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact293 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) < 2 * r.S ∨ r.X ≤ r.T + -1 + (r.M - r.T) := by
  normalize_fact b0 1 5

private theorem fact294 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact295 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact296 {r : Register} (b0 : Frame r 1 true 2) :
    r.T < r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ∨ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) < r.T ∨ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.d + 1 ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.d + 1 := by
  normalize_fact gap b0 3 3 0 0 2

private theorem fact297 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact298 {r : Register} (b0 : Yes r 1 true 2 3) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact299 {r : Register} (b0 : Yes r 1 true 2 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + r.n ∨ r.n + r.d + (-1 + r.M - r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact300 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact301 {r : Register} (b0 : No r 1 true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact302 {r : Register} (b0 : No r 1 true 2 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact303 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact304 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact305 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact306 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact307 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact308 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact309 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X - (r.M - r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact310 {r : Register} (b0 : Yes r 1 true 2 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) ∨ r.Y + 2 * r.d + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact311 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + r.n < 0 ∨ 0 < r.n + r.d + (-1 + -r.Y) := by
  normalize_fact b0 5

private theorem fact312 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact313 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact314 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (r.M - r.S) + (r.d + -r.n) < r.S + r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact315 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact316 {r : Register} (b0 : Yes r 1 true 2 5) :
    -3 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact317 {r : Register} (b0 : Yes r 1 true 2 5) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact318 {r : Register} (b0 : Yes r 1 true 2 5) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M - r.S + (r.S + r.T) - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact319 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 < r.X - (r.M - r.S + (r.S + r.T)) + r.n ∨ r.n + r.d + (-1 + r.M - r.Y) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact320 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact321 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact322 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact323 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact325 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact327 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact330 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact331 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact333 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact334 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact336 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact337 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact338 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact339 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact340 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact342 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact343 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact344 {r : Register} (b0 : Yes r (-1) false 0 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact345 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact347 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact350 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact351 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - 2 * r.T + 2 * r.n < 2 * r.S ∨ r.n + r.d + (r.M - r.T + 1 + (r.T - r.M) - r.X) ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact356 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact357 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact358 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 0 3) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact360 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact362 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact363 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact365 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact366 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 2 * (r.S + r.T) ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact367 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -1 < r.X ∨ r.Y ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 0 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact370 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact372 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact373 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact374 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact375 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact376 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact377 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact378 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact379 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact380 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact382 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact383 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact384 {r : Register} (b0 : No r (-1) false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact385 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact386 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact387 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact388 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact389 {r : Register} (b0 : No r (-1) false 1 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact390 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact391 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact392 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact393 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact394 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact395 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact396 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact397 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact399 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact400 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact403 {r : Register} (b0 : No r (-1) false 1 4 1) :
    2 * (r.S + r.T) < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact405 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 + 2 * r.S ∨ r.M - r.T + 1 + (r.T - r.M) - r.X + r.T ≤ r.d := by
  normalize_fact b0 1 4

private theorem fact406 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact408 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact409 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact410 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact411 {r : Register} (b0 : No r (-1) false 1 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (-r.T + -r.S) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact413 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact414 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact415 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact416 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact417 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact418 {r : Register} (b0 : Yes r (-1) false 1 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact419 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact420 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact421 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact422 {r : Register} (b0 : Frame r (-1) false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact423 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact424 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -4 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact425 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -3 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact426 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -2 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact427 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -1 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact428 {r : Register} (b0 : Yes r (-1) false 1 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact429 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact430 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact431 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact432 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact433 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact434 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact435 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact436 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact437 {r : Register} (b0 : No r (-1) false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact438 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact439 {r : Register} (b0 : Yes r (-1) false 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact440 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact441 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact442 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact443 {r : Register} (b0 : No r (-1) false 2 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact444 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact445 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact446 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact447 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact448 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact449 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact450 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact451 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact452 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact453 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact454 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact455 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact456 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact457 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact458 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact459 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact460 {r : Register} (b0 : No r (-1) false 2 4 1) :
    2 * (r.S + r.T) < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact461 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - 2 * r.T + (r.d - r.n) < 1 + 2 * r.S ∨ r.M - r.T + 1 + (r.T - r.M) - r.X + r.T ≤ r.d := by
  normalize_fact b0 1 4

private theorem fact462 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact463 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact464 {r : Register} (b0 : No r (-1) false 2 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (-r.T + -r.S) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact465 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact466 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact467 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact468 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact469 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact470 {r : Register} (b0 : Yes r (-1) false 2 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact471 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact472 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.X - (-r.T + -r.S) < 4 + (r.S + r.T) + r.n ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact474 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact476 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact477 {r : Register} (b0 : Yes r (-1) false 2 5) :
    -4 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact478 {r : Register} (b0 : Yes r (-1) false 2 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact479 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact480 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact481 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact482 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact483 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact485 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact486 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact487 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact490 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact491 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact492 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact493 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact495 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact496 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact497 {r : Register} (b0 : Frame r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact498 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact499 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact501 {r : Register} (b0 : Yes r (-1) true 0 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact502 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact503 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact504 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact506 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact509 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact510 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact511 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact513 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact514 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - 2 * r.T < 2 * r.S ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact515 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact516 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact517 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact518 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0 2

private theorem fact519 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact521 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y - 2 * r.T < 3 + 2 * r.S ∨ 3 * r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact522 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact523 {r : Register} (b0 : No r (-1) true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact524 {r : Register} (b0 : No r (-1) true 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact525 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact526 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact527 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact529 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 0 4) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact534 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact536 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact538 {r : Register} (b0 : Yes r (-1) true 0 4) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact539 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 0 5) :
    1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact541 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact542 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact543 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact544 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact545 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact546 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact547 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact548 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact549 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact550 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact551 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact552 {r : Register} (b0 : No r (-1) true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact553 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - r.T + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact554 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact555 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact556 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact557 {r : Register} (b0 : No r (-1) true 1 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact558 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact559 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact560 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact561 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact562 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact563 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact564 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact565 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact566 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact567 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact568 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact569 {r : Register} (b0 : No r (-1) true 1 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact570 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact571 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - 2 * r.T < 2 * r.S ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact572 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact573 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact574 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact575 {r : Register} (b0 : Frame r (-1) true 1) :
    0 < r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0 2

private theorem fact576 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact577 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact578 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact579 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact580 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact581 {r : Register} (b0 : No r (-1) true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact582 {r : Register} (b0 : No r (-1) true 1 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact583 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact584 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact585 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact586 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact587 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact588 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact589 {r : Register} (b0 : Yes r (-1) true 1 4) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact590 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact591 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact592 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact593 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact594 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact595 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact596 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact597 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact598 {r : Register} (b0 : Yes r (-1) true 1 4) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact599 {r : Register} (b0 : Yes r (-1) true 1 5) :
    1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact600 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact601 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact602 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact603 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact604 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact605 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact606 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact607 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact608 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact609 {r : Register} (b0 : No r (-1) true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact610 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact611 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact612 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact613 {r : Register} (b0 : No r (-1) true 2 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact614 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact615 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact616 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact617 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact618 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact619 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact620 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact621 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact622 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact623 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact624 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact625 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact626 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact627 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact628 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact629 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact630 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact631 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact632 {r : Register} (b0 : No r (-1) true 2 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact633 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.T + (r.M - r.T + 1 + (r.T - r.M)) ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact634 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y - 2 * r.T < 2 * r.S ∨ r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact635 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact636 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact637 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact638 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact639 {r : Register} (b0 : No r (-1) true 2 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact640 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact641 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact642 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact643 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact644 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact645 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact646 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact647 {r : Register} (b0 : Yes r (-1) true 2 4) :
    0 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact648 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact649 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact650 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact651 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact652 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact653 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact654 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact655 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact656 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 q; have f7 := fact7 q; have f8 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact9 n; have f6 := fact7 q; have f7 := fact10 p; have f8 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 q; have f7 := fact7 q; have f8 := fact8 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact11 n
  have f4 := fact5 q; have f5 := fact6 q; have f6 := fact7 q; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact14 n; have f6 := fact15 q; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact9 n; have f3 := fact15 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact16 h; have f6 := fact18 n; have f7 := fact15 q
  have f8 := fact12 p; have f9 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact2 h; have f6 := fact4 h; have f7 := fact16 h
  have f8 := fact21 n; have f9 := fact22 q; have f10 := fact15 q; have f11 := fact23 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact24 q; have f6 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact24 q; have f6 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact24 q; have f6 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact11 n; have f6 := fact24 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact25 h; have f1 := fact26 h; have f2 := fact13 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact14 n; have f7 := fact27 q
  have f8 := fact28 q; have f9 := fact8 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact29 h
  have f8 := fact30 n; have f9 := fact31 q; have f10 := fact32 q; have f11 := fact28 q
  have f12 := fact10 p; have f13 := fact8 p; have f14 := fact33 p; have f15 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 n; have f3 := fact32 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact20 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact16 h; have f6 := fact17 h; have f7 := fact35 h
  have f8 := fact21 n; have f9 := fact36 n; have f10 := fact31 q; have f11 := fact32 q
  have f12 := fact28 q; have f13 := fact12 p; have f14 := fact10 p; have f15 := fact8 p
  have f16 := fact33 p; have f17 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact37 n; have f7 := fact12 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 1) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact13 h; have f3 := fact1 h
  have f4 := fact20 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact4 h
  have f8 := fact38 n; have f9 := fact39 n; have f10 := fact40 q; have f11 := fact41 q
  have f12 := fact42 q; have f13 := fact43 q; have f14 := fact44 q; have f15 := fact45 q
  have f16 := fact46 q; have f17 := fact47 q; have f18 := fact12 p; have f19 := fact8 p
  have f20 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 2) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact13 h; have f3 := fact1 h
  have f4 := fact19 h; have f5 := fact48 h; have f6 := fact20 h; have f7 := fact2 h
  have f8 := fact3 h; have f9 := fact4 h; have f10 := fact17 h; have f11 := fact29 h
  have f12 := fact49 n; have f13 := fact40 q; have f14 := fact41 q; have f15 := fact42 q
  have f16 := fact43 q; have f17 := fact44 q; have f18 := fact45 q; have f19 := fact46 q
  have f20 := fact50 q; have f21 := fact12 p; have f22 := fact51 p; have f23 := fact52 p
  have f24 := fact53 p; have f25 := fact54 p; have f26 := fact10 p; have f27 := fact8 p
  have f28 := fact34 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact55 n; have f7 := fact40 q
  have f8 := fact56 q; have f9 := fact12 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p
    · exact cell_p00_0_1 h q p n
    · exact cell_p00_0_2 h q p
    · exact cell_p00_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q p n
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q p n
    · exact cell_p00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q p
    · exact cell_p00_2_1 h q p
    · exact cell_p00_2_2 h q p
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q p n
    · exact cell_p00_3_1 h q p n
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q p n

private theorem std_p00 {r : Register} (h : Frame r 1 false 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p00_4_0 h p n
  · exact cell_p00_4_1 h q p n
  · exact cell_p00_4_2 h q p n
  · exact cell_p00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact62 h; have f6 := fact63 h; have f7 := fact64 q
  have f8 := fact65 q; have f9 := fact66 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact68 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact62 h; have f6 := fact69 n; have f7 := fact65 q
  have f8 := fact70 q; have f9 := fact66 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact62 h; have f6 := fact63 h; have f7 := fact64 q
  have f8 := fact65 q; have f9 := fact66 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact62 h; have f6 := fact71 n; have f7 := fact64 q
  have f8 := fact65 q; have f9 := fact66 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact68 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact73 n
  have f8 := fact74 q; have f9 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact69 n; have f3 := fact74 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact68 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact76 h
  have f8 := fact78 n; have f9 := fact74 q; have f10 := fact75 p; have f11 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact57 h; have f1 := fact79 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact72 h; have f5 := fact68 h; have f6 := fact60 h; have f7 := fact61 h
  have f8 := fact76 h; have f9 := fact71 n; have f10 := fact80 n; have f11 := fact81 q
  have f12 := fact74 q; have f13 := fact82 q; have f14 := fact83 q; have f15 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact84 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact84 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact84 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact72 h; have f3 := fact68 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact71 n; have f7 := fact84 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact68 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact73 n
  have f8 := fact85 q; have f9 := fact86 q; have f10 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact57 h; have f1 := fact87 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact72 h; have f5 := fact68 h; have f6 := fact60 h; have f7 := fact61 h
  have f8 := fact62 h; have f9 := fact88 n; have f10 := fact89 q; have f11 := fact90 q
  have f12 := fact91 q; have f13 := fact85 q; have f14 := fact86 q; have f15 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact62 h; have f7 := fact78 n
  have f8 := fact89 q; have f9 := fact90 q; have f10 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact57 h; have f1 := fact87 h; have f2 := fact79 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact72 h; have f6 := fact60 h; have f7 := fact61 h
  have f8 := fact92 h; have f9 := fact71 n; have f10 := fact80 n; have f11 := fact93 n
  have f12 := fact94 q; have f13 := fact91 q; have f14 := fact85 q; have f15 := fact86 q
  have f16 := fact75 p; have f17 := fact95 p; have f18 := fact96 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_0 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 0) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact72 h; have f3 := fact68 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact62 h; have f7 := fact97 n
  have f8 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 1) : False := by
  have f0 := fact57 h; have f1 := fact87 h; have f2 := fact79 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact72 h; have f6 := fact98 h; have f7 := fact68 h
  have f8 := fact60 h; have f9 := fact61 h; have f10 := fact62 h; have f11 := fact76 h
  have f12 := fact77 h; have f13 := fact99 n; have f14 := fact100 q; have f15 := fact101 q
  have f16 := fact75 p; have f17 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 2) : False := by
  have f0 := fact79 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact62 h; have f7 := fact102 n
  have f8 := fact103 q; have f9 := fact101 q; have f10 := fact75 p; have f11 := fact104 p
  have f12 := fact105 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 3) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact72 h
  have f4 := fact68 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact62 h
  have f8 := fact106 n; have f9 := fact103 q; have f10 := fact107 q; have f11 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q p
    · exact cell_p01_0_1 h q n
    · exact cell_p01_0_2 h q p
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q p n
    · exact cell_p01_1_1 h q n
    · exact cell_p01_1_2 h q p n
    · exact cell_p01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q p
    · exact cell_p01_2_1 h q p
    · exact cell_p01_2_2 h q p
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p n
    · exact cell_p01_3_1 h q p n
    · exact cell_p01_3_2 h q p n
    · exact cell_p01_3_3 h q p n

private theorem std_p01 {r : Register} (h : Frame r 1 false 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p01_4_0 h p n
  · exact cell_p01_4_1 h q p n
  · exact cell_p01_4_2 h q p n
  · exact cell_p01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 q
  have f4 := fact112 q; have f5 := fact113 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact115 n
  have f4 := fact112 q; have f5 := fact116 q; have f6 := fact113 q; have f7 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 q
  have f4 := fact112 q; have f5 := fact113 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact110 h; have f3 := fact111 q
  have f4 := fact112 q; have f5 := fact113 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact121 n; have f6 := fact122 q; have f7 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact123 h; have f1 := fact124 h; have f2 := fact115 n; have f3 := fact122 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact123 h; have f6 := fact125 n; have f7 := fact122 q
  have f8 := fact117 p; have f9 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact126 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact120 h
  have f4 := fact110 h; have f5 := fact123 h; have f6 := fact124 h; have f7 := fact127 n
  have f8 := fact122 q; have f9 := fact128 q; have f10 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact129 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact129 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact129 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact130 n; have f6 := fact129 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact121 n; have f6 := fact131 q; have f7 := fact132 q
  have f8 := fact117 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact108 h; have f1 := fact119 h; have f2 := fact133 h; have f3 := fact109 h
  have f4 := fact110 h; have f5 := fact134 h; have f6 := fact135 n; have f7 := fact136 q
  have f8 := fact137 q; have f9 := fact138 q; have f10 := fact131 q; have f11 := fact132 q
  have f12 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact110 h; have f6 := fact125 n; have f7 := fact137 q
  have f8 := fact117 p; have f9 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact108 h; have f1 := fact119 h; have f2 := fact109 h; have f3 := fact110 h
  have f4 := fact139 h; have f5 := fact127 n; have f6 := fact140 n; have f7 := fact141 q
  have f8 := fact137 q; have f9 := fact131 q; have f10 := fact132 q; have f11 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 0) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact110 h; have f6 := fact143 n; have f7 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 1) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact133 h
  have f4 := fact109 h; have f5 := fact120 h; have f6 := fact110 h; have f7 := fact134 h
  have f8 := fact144 n; have f9 := fact145 n; have f10 := fact146 q; have f11 := fact147 q
  have f12 := fact148 q; have f13 := fact149 q; have f14 := fact150 q; have f15 := fact151 q
  have f16 := fact117 p; have f17 := fact142 p; have f18 := fact114 p; have f19 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 2) : False := by
  have f0 := fact126 h; have f1 := fact108 h; have f2 := fact118 h; have f3 := fact119 h
  have f4 := fact133 h; have f5 := fact109 h; have f6 := fact120 h; have f7 := fact110 h
  have f8 := fact134 h; have f9 := fact124 h; have f10 := fact153 n; have f11 := fact146 q
  have f12 := fact147 q; have f13 := fact148 q; have f14 := fact150 q; have f15 := fact154 q
  have f16 := fact117 p; have f17 := fact155 p; have f18 := fact142 p; have f19 := fact114 p
  have f20 := fact152 p; have f21 := fact156 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 3) : False := by
  have f0 := fact108 h; have f1 := fact118 h; have f2 := fact119 h; have f3 := fact109 h
  have f4 := fact120 h; have f5 := fact110 h; have f6 := fact157 n; have f7 := fact146 q
  have f8 := fact158 q; have f9 := fact117 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p
    · exact cell_p02_0_1 h q p n
    · exact cell_p02_0_2 h q p
    · exact cell_p02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q p n
    · exact cell_p02_1_1 h q n
    · exact cell_p02_1_2 h q p n
    · exact cell_p02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p
    · exact cell_p02_2_1 h q p
    · exact cell_p02_2_2 h q p
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q p n
    · exact cell_p02_3_1 h q p n
    · exact cell_p02_3_2 h q p n
    · exact cell_p02_3_3 h q p n

private theorem std_p02 {r : Register} (h : Frame r 1 false 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p02_4_0 h p n
  · exact cell_p02_4_1 h q p n
  · exact cell_p02_4_2 h q p n
  · exact cell_p02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 q
  have f4 := fact163 q; have f5 := fact164 q; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact166 n
  have f4 := fact163 q; have f5 := fact167 q; have f6 := fact164 q; have f7 := fact168 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 q
  have f4 := fact163 q; have f5 := fact164 q; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact161 h; have f3 := fact162 q
  have f4 := fact163 q; have f5 := fact164 q; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact172 n; have f6 := fact173 q; have f7 := fact168 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact174 h; have f1 := fact175 h; have f2 := fact166 n; have f3 := fact173 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact174 h; have f6 := fact176 n; have f7 := fact173 q
  have f8 := fact168 p; have f9 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact177 h
  have f4 := fact171 h; have f5 := fact160 h; have f6 := fact161 h; have f7 := fact174 h
  have f8 := fact178 n; have f9 := fact179 q; have f10 := fact173 q; have f11 := fact180 q
  have f12 := fact181 q; have f13 := fact168 p; have f14 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact182 q; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact170 h; have f1 := fact159 h; have f2 := fact161 h; have f3 := fact166 n
  have f4 := fact183 q; have f5 := fact184 q; have f6 := fact182 q; have f7 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact182 q; have f6 := fact165 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact185 n; have f6 := fact182 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact161 h; have f5 := fact172 n; have f6 := fact186 q; have f7 := fact187 q
  have f8 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact170 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact161 h
  have f4 := fact188 n; have f5 := fact189 q; have f6 := fact187 q; have f7 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact174 h; have f1 := fact175 h; have f2 := fact176 n; have f3 := fact186 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact170 h; have f1 := fact159 h; have f2 := fact160 h; have f3 := fact161 h
  have f4 := fact178 n; have f5 := fact190 q; have f6 := fact189 q; have f7 := fact187 q
  have f8 := fact165 p; have f9 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 0) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact160 h; have f5 := fact161 h; have f6 := fact192 n; have f7 := fact168 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 1) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact160 h; have f5 := fact161 h; have f6 := fact193 n; have f7 := fact194 q
  have f8 := fact195 q; have f9 := fact196 q; have f10 := fact197 q; have f11 := fact198 q
  have f12 := fact199 q; have f13 := fact200 q; have f14 := fact201 q; have f15 := fact202 q
  have f16 := fact168 p; have f17 := fact165 p; have f18 := fact203 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 2) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact160 h; have f5 := fact161 h; have f6 := fact204 n; have f7 := fact205 q
  have f8 := fact194 q; have f9 := fact191 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 3) : False := by
  have f0 := fact169 h; have f1 := fact170 h; have f2 := fact159 h; have f3 := fact171 h
  have f4 := fact160 h; have f5 := fact161 h; have f6 := fact206 n; have f7 := fact194 q
  have f8 := fact207 q; have f9 := fact168 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p
    · exact cell_p10_0_1 h q p n
    · exact cell_p10_0_2 h q p
    · exact cell_p10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q p n
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q p n
    · exact cell_p10_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p
    · exact cell_p10_2_1 h q p n
    · exact cell_p10_2_2 h q p
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p n
    · exact cell_p10_3_1 h q p n
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q p n

private theorem std_p10 {r : Register} (h : Frame r 1 true 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p10_4_0 h p n
  · exact cell_p10_4_1 h q p n
  · exact cell_p10_4_2 h q p n
  · exact cell_p10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact214 h; have f7 := fact215 q
  have f8 := fact216 q; have f9 := fact217 q; have f10 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact211 h; have f3 := fact212 h
  have f4 := fact213 h; have f5 := fact214 h; have f6 := fact219 n; have f7 := fact216 q
  have f8 := fact220 q; have f9 := fact217 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact214 h; have f7 := fact215 q
  have f8 := fact216 q; have f9 := fact217 q; have f10 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact212 h
  have f4 := fact213 h; have f5 := fact214 h; have f6 := fact221 h; have f7 := fact222 n
  have f8 := fact215 q; have f9 := fact216 q; have f10 := fact217 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact211 h; have f5 := fact212 h; have f6 := fact213 h; have f7 := fact224 n
  have f8 := fact225 q; have f9 := fact226 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact227 h; have f1 := fact228 h; have f2 := fact219 n; have f3 := fact225 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact211 h; have f5 := fact212 h; have f6 := fact213 h; have f7 := fact227 h
  have f8 := fact229 n; have f9 := fact225 q; have f10 := fact226 p; have f11 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact208 h; have f1 := fact230 h; have f2 := fact209 h; have f3 := fact210 h
  have f4 := fact223 h; have f5 := fact211 h; have f6 := fact212 h; have f7 := fact213 h
  have f8 := fact214 h; have f9 := fact227 h; have f10 := fact222 n; have f11 := fact231 n
  have f12 := fact232 q; have f13 := fact225 q; have f14 := fact233 q; have f15 := fact234 q
  have f16 := fact226 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact223 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact235 q; have f7 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact223 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact235 q; have f7 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact223 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact235 q; have f7 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact223 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact222 n; have f7 := fact235 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact211 h; have f5 := fact212 h; have f6 := fact213 h; have f7 := fact224 n
  have f8 := fact236 q; have f9 := fact237 q; have f10 := fact226 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact209 h; have f1 := fact223 h; have f2 := fact211 h; have f3 := fact212 h
  have f4 := fact214 h; have f5 := fact221 h; have f6 := fact238 n; have f7 := fact239 q
  have f8 := fact236 q; have f9 := fact237 q; have f10 := fact218 p; have f11 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact214 h; have f7 := fact229 n
  have f8 := fact241 q; have f9 := fact242 q; have f10 := fact218 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact209 h; have f1 := fact223 h; have f2 := fact211 h; have f3 := fact212 h
  have f4 := fact214 h; have f5 := fact221 h; have f6 := fact231 n; have f7 := fact239 q
  have f8 := fact236 q; have f9 := fact237 q; have f10 := fact218 p; have f11 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_0 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 0) : False := by
  have f0 := fact209 h; have f1 := fact210 h; have f2 := fact223 h; have f3 := fact211 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact214 h; have f7 := fact243 n
  have f8 := fact226 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 1) : False := by
  have f0 := fact208 h; have f1 := fact230 h; have f2 := fact209 h; have f3 := fact210 h
  have f4 := fact223 h; have f5 := fact211 h; have f6 := fact212 h; have f7 := fact213 h
  have f8 := fact214 h; have f9 := fact221 h; have f10 := fact244 n; have f11 := fact245 q
  have f12 := fact246 q; have f13 := fact247 q; have f14 := fact248 q; have f15 := fact249 q
  have f16 := fact250 q; have f17 := fact251 q; have f18 := fact252 q; have f19 := fact226 p
  have f20 := fact218 p; have f21 := fact253 p; have f22 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 2) : False := by
  have f0 := fact230 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact212 h; have f5 := fact213 h; have f6 := fact214 h; have f7 := fact254 n
  have f8 := fact255 q; have f9 := fact245 q; have f10 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 3) : False := by
  have f0 := fact208 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact223 h
  have f4 := fact211 h; have f5 := fact212 h; have f6 := fact213 h; have f7 := fact214 h
  have f8 := fact256 n; have f9 := fact245 q; have f10 := fact257 q; have f11 := fact226 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q p
    · exact cell_p11_0_1 h q n
    · exact cell_p11_0_2 h q p
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q p n
    · exact cell_p11_1_1 h q n
    · exact cell_p11_1_2 h q p n
    · exact cell_p11_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q p
    · exact cell_p11_2_1 h q p
    · exact cell_p11_2_2 h q p
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p n
    · exact cell_p11_3_1 h q p n
    · exact cell_p11_3_2 h q p n
    · exact cell_p11_3_3 h q p n

private theorem std_p11 {r : Register} (h : Frame r 1 true 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p11_4_0 h p n
  · exact cell_p11_4_1 h q p n
  · exact cell_p11_4_2 h q p n
  · exact cell_p11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact260 h; have f3 := fact261 h
  have f4 := fact262 h; have f5 := fact263 q; have f6 := fact264 q; have f7 := fact265 q
  have f8 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact260 h; have f3 := fact261 h
  have f4 := fact262 h; have f5 := fact267 n; have f6 := fact265 q; have f7 := fact268 p
  have f8 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact260 h; have f3 := fact261 h
  have f4 := fact262 h; have f5 := fact263 q; have f6 := fact264 q; have f7 := fact265 q
  have f8 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact260 h; have f3 := fact261 h
  have f4 := fact262 h; have f5 := fact269 n; have f6 := fact263 q; have f7 := fact264 q
  have f8 := fact265 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact271 n; have f6 := fact272 q; have f7 := fact273 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact274 h; have f1 := fact275 h; have f2 := fact267 n; have f3 := fact272 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact276 h; have f1 := fact258 h; have f2 := fact259 h; have f3 := fact270 h
  have f4 := fact260 h; have f5 := fact261 h; have f6 := fact274 h; have f7 := fact277 n
  have f8 := fact278 q; have f9 := fact279 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact259 h; have f1 := fact270 h; have f2 := fact280 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact281 h; have f6 := fact274 h; have f7 := fact275 h
  have f8 := fact282 n; have f9 := fact283 q; have f10 := fact272 q; have f11 := fact284 q
  have f12 := fact285 q; have f13 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact286 q; have f6 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact258 h; have f1 := fact270 h; have f2 := fact260 h; have f3 := fact267 n
  have f4 := fact287 q; have f5 := fact288 q; have f6 := fact286 q; have f7 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact286 q; have f6 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact269 n; have f6 := fact286 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact271 n; have f6 := fact289 q; have f7 := fact290 q
  have f8 := fact273 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact291 h; have f1 := fact258 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact262 h; have f5 := fact292 n; have f6 := fact293 q; have f7 := fact290 q
  have f8 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact258 h; have f1 := fact270 h; have f2 := fact260 h; have f3 := fact262 h
  have f4 := fact277 n; have f5 := fact294 q; have f6 := fact295 q; have f7 := fact290 q
  have f8 := fact266 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact280 h
  have f4 := fact260 h; have f5 := fact261 h; have f6 := fact262 h; have f7 := fact281 h
  have f8 := fact296 h; have f9 := fact282 n; have f10 := fact297 n; have f11 := fact298 q
  have f12 := fact295 q; have f13 := fact293 q; have f14 := fact290 q; have f15 := fact268 p
  have f16 := fact266 p; have f17 := fact299 p; have f18 := fact279 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 0) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact262 h; have f6 := fact300 n; have f7 := fact273 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 1) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact280 h
  have f4 := fact260 h; have f5 := fact261 h; have f6 := fact262 h; have f7 := fact281 h
  have f8 := fact301 n; have f9 := fact302 n; have f10 := fact303 q; have f11 := fact304 q
  have f12 := fact305 q; have f13 := fact306 q; have f14 := fact307 q; have f15 := fact308 q
  have f16 := fact309 q; have f17 := fact310 q; have f18 := fact273 p; have f19 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 2) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact280 h
  have f4 := fact260 h; have f5 := fact261 h; have f6 := fact262 h; have f7 := fact281 h
  have f8 := fact311 n; have f9 := fact312 q; have f10 := fact303 q; have f11 := fact304 q
  have f12 := fact305 q; have f13 := fact306 q; have f14 := fact307 q; have f15 := fact308 q
  have f16 := fact309 q; have f17 := fact313 q; have f18 := fact314 q; have f19 := fact273 p
  have f20 := fact315 p; have f21 := fact316 p; have f22 := fact317 p; have f23 := fact318 p
  have f24 := fact266 p; have f25 := fact319 p; have f26 := fact299 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 3) : False := by
  have f0 := fact258 h; have f1 := fact259 h; have f2 := fact270 h; have f3 := fact260 h
  have f4 := fact261 h; have f5 := fact262 h; have f6 := fact320 n; have f7 := fact303 q
  have f8 := fact313 q; have f9 := fact273 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p
    · exact cell_p12_0_1 h q p n
    · exact cell_p12_0_2 h q p
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q p n
    · exact cell_p12_1_1 h q n
    · exact cell_p12_1_2 h q p n
    · exact cell_p12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p
    · exact cell_p12_2_1 h q p n
    · exact cell_p12_2_2 h q p
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p n
    · exact cell_p12_3_1 h q p n
    · exact cell_p12_3_2 h q p n
    · exact cell_p12_3_3 h q p n

private theorem std_p12 {r : Register} (h : Frame r 1 true 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p12_4_0 h p n
  · exact cell_p12_4_1 h q p n
  · exact cell_p12_4_2 h q p n
  · exact cell_p12_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact323 h; have f3 := fact324 h
  have f4 := fact325 h; have f5 := fact326 q; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact323 h; have f3 := fact324 h
  have f4 := fact325 h; have f5 := fact330 n; have f6 := fact328 q; have f7 := fact331 p
  have f8 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact322 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact332 h
  have f4 := fact333 n; have f5 := fact326 q; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact334 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact323 h; have f3 := fact324 h
  have f4 := fact325 h; have f5 := fact326 q; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact336 n; have f6 := fact337 q; have f7 := fact334 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact330 n; have f3 := fact337 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact340 h; have f1 := fact321 h; have f2 := fact335 h; have f3 := fact322 h
  have f4 := fact341 h; have f5 := fact323 h; have f6 := fact325 h; have f7 := fact338 h
  have f8 := fact342 n; have f9 := fact343 q; have f10 := fact337 q; have f11 := fact344 q
  have f12 := fact334 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact338 h; have f6 := fact345 n; have f7 := fact337 q
  have f8 := fact334 p; have f9 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact346 q; have f6 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact346 q; have f6 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact333 n; have f6 := fact346 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact325 h; have f5 := fact346 q; have f6 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact340 h; have f1 := fact347 h; have f2 := fact335 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact325 h; have f6 := fact336 n; have f7 := fact348 q
  have f8 := fact349 q; have f9 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact340 h; have f1 := fact321 h; have f2 := fact335 h; have f3 := fact322 h
  have f4 := fact350 h; have f5 := fact323 h; have f6 := fact324 h; have f7 := fact325 h
  have f8 := fact351 n; have f9 := fact348 q; have f10 := fact352 q; have f11 := fact349 q
  have f12 := fact353 q; have f13 := fact334 p; have f14 := fact331 p; have f15 := fact329 p
  have f16 := fact354 p; have f17 := fact355 p; have f18 := fact356 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact357 h; have f1 := fact340 h; have f2 := fact347 h; have f3 := fact321 h
  have f4 := fact335 h; have f5 := fact358 h; have f6 := fact341 h; have f7 := fact350 h
  have f8 := fact323 h; have f9 := fact324 h; have f10 := fact325 h; have f11 := fact342 n
  have f12 := fact359 q; have f13 := fact352 q; have f14 := fact349 q; have f15 := fact353 q
  have f16 := fact329 p; have f17 := fact355 p; have f18 := fact356 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact345 n; have f3 := fact353 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 0) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact325 h; have f6 := fact360 n; have f7 := fact334 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 1) : False := by
  have f0 := fact340 h; have f1 := fact347 h; have f2 := fact321 h; have f3 := fact335 h
  have f4 := fact322 h; have f5 := fact361 h; have f6 := fact323 h; have f7 := fact324 h
  have f8 := fact325 h; have f9 := fact362 n; have f10 := fact363 n; have f11 := fact364 q
  have f12 := fact365 q; have f13 := fact366 q; have f14 := fact367 q; have f15 := fact368 q
  have f16 := fact369 q; have f17 := fact334 p; have f18 := fact331 p; have f19 := fact329 p
  have f20 := fact356 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 2) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact325 h; have f6 := fact370 n; have f7 := fact365 q
  have f8 := fact371 q; have f9 := fact334 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 3) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact325 h; have f6 := fact372 n; have f7 := fact364 q
  have f8 := fact365 q; have f9 := fact356 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p
    · exact cell_m00_0_1 h q p n
    · exact cell_m00_0_2 h q p n
    · exact cell_m00_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q p n
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q p n
    · exact cell_m00_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q p
    · exact cell_m00_2_1 h q p
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q p n
    · exact cell_m00_3_1 h q p n
    · exact cell_m00_3_2 h q p n
    · exact cell_m00_3_3 h q n

private theorem std_m00 {r : Register} (h : Frame r (-1) false 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m00_4_0 h p n
  · exact cell_m00_4_1 h q p n
  · exact cell_m00_4_2 h q p n
  · exact cell_m00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact376 h
  have f4 := fact377 h; have f5 := fact378 h; have f6 := fact379 h; have f7 := fact380 q
  have f8 := fact381 q; have f9 := fact382 q; have f10 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact376 h
  have f4 := fact377 h; have f5 := fact378 h; have f6 := fact384 n; have f7 := fact381 q
  have f8 := fact382 q; have f9 := fact385 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact376 h
  have f4 := fact377 h; have f5 := fact378 h; have f6 := fact386 n; have f7 := fact380 q
  have f8 := fact381 q; have f9 := fact382 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact376 h
  have f4 := fact377 h; have f5 := fact378 h; have f6 := fact379 h; have f7 := fact380 q
  have f8 := fact381 q; have f9 := fact382 q; have f10 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact376 h; have f6 := fact377 h; have f7 := fact389 n
  have f8 := fact390 q; have f9 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact392 h; have f1 := fact393 h; have f2 := fact384 n; have f3 := fact390 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact373 h; have f1 := fact394 h; have f2 := fact374 h; have f3 := fact375 h
  have f4 := fact387 h; have f5 := fact376 h; have f6 := fact377 h; have f7 := fact378 h
  have f8 := fact392 h; have f9 := fact386 n; have f10 := fact395 n; have f11 := fact396 q
  have f12 := fact390 q; have f13 := fact397 q; have f14 := fact398 q; have f15 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact376 h; have f6 := fact377 h; have f7 := fact392 h
  have f8 := fact399 n; have f9 := fact390 q; have f10 := fact391 p; have f11 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact400 q; have f7 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact400 q; have f7 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact374 h; have f1 := fact375 h; have f2 := fact387 h; have f3 := fact388 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact386 n; have f7 := fact400 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact400 q; have f7 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact376 h; have f6 := fact377 h; have f7 := fact389 n
  have f8 := fact401 q; have f9 := fact402 q; have f10 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact373 h; have f1 := fact375 h; have f2 := fact387 h; have f3 := fact388 h
  have f4 := fact377 h; have f5 := fact378 h; have f6 := fact379 h; have f7 := fact403 n
  have f8 := fact404 q; have f9 := fact405 q; have f10 := fact401 q; have f11 := fact402 q
  have f12 := fact391 p; have f13 := fact383 p; have f14 := fact406 p; have f15 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact373 h; have f1 := fact408 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact378 h; have f7 := fact379 h
  have f8 := fact395 n; have f9 := fact405 q; have f10 := fact401 q; have f11 := fact402 q
  have f12 := fact383 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact378 h; have f7 := fact399 n
  have f8 := fact404 q; have f9 := fact409 q; have f10 := fact383 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_0 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 0) : False := by
  have f0 := fact374 h; have f1 := fact375 h; have f2 := fact387 h; have f3 := fact388 h
  have f4 := fact376 h; have f5 := fact377 h; have f6 := fact378 h; have f7 := fact410 n
  have f8 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 1) : False := by
  have f0 := fact373 h; have f1 := fact394 h; have f2 := fact374 h; have f3 := fact375 h
  have f4 := fact387 h; have f5 := fact388 h; have f6 := fact376 h; have f7 := fact377 h
  have f8 := fact378 h; have f9 := fact411 n; have f10 := fact412 q; have f11 := fact413 q
  have f12 := fact414 q; have f13 := fact415 q; have f14 := fact416 q; have f15 := fact417 q
  have f16 := fact418 q; have f17 := fact419 q; have f18 := fact391 p; have f19 := fact383 p
  have f20 := fact406 p; have f21 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 2) : False := by
  have f0 := fact373 h; have f1 := fact374 h; have f2 := fact375 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact376 h; have f6 := fact377 h; have f7 := fact378 h
  have f8 := fact420 n; have f9 := fact413 q; have f10 := fact421 q; have f11 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 3) : False := by
  have f0 := fact422 h; have f1 := fact373 h; have f2 := fact408 h; have f3 := fact394 h
  have f4 := fact374 h; have f5 := fact375 h; have f6 := fact387 h; have f7 := fact388 h
  have f8 := fact376 h; have f9 := fact377 h; have f10 := fact378 h; have f11 := fact393 h
  have f12 := fact423 n; have f13 := fact412 q; have f14 := fact413 q; have f15 := fact414 q
  have f16 := fact415 q; have f17 := fact416 q; have f18 := fact417 q; have f19 := fact418 q
  have f20 := fact419 q; have f21 := fact391 p; have f22 := fact424 p; have f23 := fact425 p
  have f24 := fact426 p; have f25 := fact427 p; have f26 := fact428 p; have f27 := fact429 p
  have f28 := fact383 p; have f29 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q p
    · exact cell_m01_0_1 h q n
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q p n
    · exact cell_m01_1_1 h q n
    · exact cell_m01_1_2 h q p n
    · exact cell_m01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q p
    · exact cell_m01_2_1 h q p
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p n
    · exact cell_m01_3_1 h q p n
    · exact cell_m01_3_2 h q p n
    · exact cell_m01_3_3 h q p n

private theorem std_m01 {r : Register} (h : Frame r (-1) false 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m01_4_0 h p n
  · exact cell_m01_4_1 h q p n
  · exact cell_m01_4_2 h q p n
  · exact cell_m01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact431 h; have f2 := fact432 h; have f3 := fact433 q
  have f4 := fact434 q; have f5 := fact435 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact430 h; have f1 := fact431 h; have f2 := fact432 h; have f3 := fact437 n
  have f4 := fact434 q; have f5 := fact435 q; have f6 := fact438 q; have f7 := fact439 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact431 h; have f2 := fact432 h; have f3 := fact433 q
  have f4 := fact434 q; have f5 := fact435 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact431 h; have f2 := fact432 h; have f3 := fact433 q
  have f4 := fact434 q; have f5 := fact435 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact443 n; have f6 := fact444 q; have f7 := fact439 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact445 h; have f1 := fact446 h; have f2 := fact437 n; have f3 := fact444 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact430 h; have f3 := fact440 h
  have f4 := fact441 h; have f5 := fact431 h; have f6 := fact442 h; have f7 := fact432 h
  have f8 := fact445 h; have f9 := fact449 n; have f10 := fact450 n; have f11 := fact451 q
  have f12 := fact444 q; have f13 := fact452 q; have f14 := fact453 q; have f15 := fact439 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact445 h; have f6 := fact454 n; have f7 := fact444 q
  have f8 := fact439 p; have f9 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact455 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact455 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact449 n; have f6 := fact455 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact455 q; have f6 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact443 n; have f6 := fact456 q; have f7 := fact457 q
  have f8 := fact439 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact430 h; have f1 := fact441 h; have f2 := fact458 h; have f3 := fact431 h
  have f4 := fact432 h; have f5 := fact459 h; have f6 := fact460 n; have f7 := fact461 q
  have f8 := fact456 q; have f9 := fact457 q; have f10 := fact436 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact447 h; have f1 := fact430 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact432 h; have f5 := fact449 n; have f6 := fact450 n; have f7 := fact461 q
  have f8 := fact456 q; have f9 := fact457 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact432 h; have f6 := fact454 n; have f7 := fact462 q
  have f8 := fact439 p; have f9 := fact436 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 0) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact432 h; have f6 := fact463 n; have f7 := fact439 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 1) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact432 h; have f6 := fact464 n; have f7 := fact465 q
  have f8 := fact466 q; have f9 := fact467 q; have f10 := fact468 q; have f11 := fact469 q
  have f12 := fact470 q; have f13 := fact471 q; have f14 := fact439 p; have f15 := fact472 p
  have f16 := fact436 p; have f17 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 2) : False := by
  have f0 := fact430 h; have f1 := fact440 h; have f2 := fact441 h; have f3 := fact431 h
  have f4 := fact442 h; have f5 := fact432 h; have f6 := fact474 n; have f7 := fact465 q
  have f8 := fact475 q; have f9 := fact439 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 3) : False := by
  have f0 := fact447 h; have f1 := fact430 h; have f2 := fact440 h; have f3 := fact441 h
  have f4 := fact431 h; have f5 := fact442 h; have f6 := fact432 h; have f7 := fact446 h
  have f8 := fact476 n; have f9 := fact465 q; have f10 := fact466 q; have f11 := fact467 q
  have f12 := fact468 q; have f13 := fact469 q; have f14 := fact470 q; have f15 := fact471 q
  have f16 := fact439 p; have f17 := fact477 p; have f18 := fact478 p; have f19 := fact472 p
  have f20 := fact436 p; have f21 := fact479 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p
    · exact cell_m02_0_1 h q p n
    · exact cell_m02_0_2 h q p
    · exact cell_m02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q p n
    · exact cell_m02_1_1 h q n
    · exact cell_m02_1_2 h q p n
    · exact cell_m02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q p
    · exact cell_m02_2_1 h q p
    · exact cell_m02_2_2 h q n
    · exact cell_m02_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q p n
    · exact cell_m02_3_1 h q p n
    · exact cell_m02_3_2 h q n
    · exact cell_m02_3_3 h q p n

private theorem std_m02 {r : Register} (h : Frame r (-1) false 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m02_4_0 h p n
  · exact cell_m02_4_1 h q p n
  · exact cell_m02_4_2 h q p n
  · exact cell_m02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact483 q
  have f4 := fact484 q; have f5 := fact485 q; have f6 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact487 n
  have f4 := fact484 q; have f5 := fact485 q; have f6 := fact488 q; have f7 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact483 q
  have f4 := fact484 q; have f5 := fact485 q; have f6 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact483 q
  have f4 := fact484 q; have f5 := fact485 q; have f6 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact493 n; have f6 := fact494 q; have f7 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact495 h; have f1 := fact496 h; have f2 := fact487 n; have f3 := fact494 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact497 h; have f3 := fact480 h
  have f4 := fact498 h; have f5 := fact492 h; have f6 := fact482 h; have f7 := fact495 h
  have f8 := fact499 n; have f9 := fact500 q; have f10 := fact494 q; have f11 := fact501 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact495 h; have f6 := fact502 n; have f7 := fact494 q
  have f8 := fact489 p; have f9 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact503 q; have f6 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact491 h; have f1 := fact480 h; have f2 := fact482 h; have f3 := fact487 n
  have f4 := fact504 q; have f5 := fact503 q; have f6 := fact505 q; have f7 := fact486 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact506 n; have f6 := fact503 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact503 q; have f6 := fact486 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact482 h; have f5 := fact493 n; have f6 := fact507 q; have f7 := fact508 q
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact480 h; have f1 := fact509 h; have f2 := fact481 h; have f3 := fact482 h
  have f4 := fact496 h; have f5 := fact510 n; have f6 := fact511 q; have f7 := fact512 q
  have f8 := fact513 q; have f9 := fact514 q; have f10 := fact507 q; have f11 := fact508 q
  have f12 := fact489 p; have f13 := fact515 p; have f14 := fact516 p; have f15 := fact517 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact509 h
  have f4 := fact492 h; have f5 := fact481 h; have f6 := fact482 h; have f7 := fact518 h
  have f8 := fact499 n; have f9 := fact519 n; have f10 := fact520 q; have f11 := fact512 q
  have f12 := fact521 q; have f13 := fact507 q; have f14 := fact508 q; have f15 := fact515 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact495 h; have f1 := fact496 h; have f2 := fact502 n; have f3 := fact508 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 0) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact522 n; have f7 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 1) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact497 h; have f3 := fact480 h
  have f4 := fact498 h; have f5 := fact492 h; have f6 := fact481 h; have f7 := fact482 h
  have f8 := fact523 n; have f9 := fact524 n; have f10 := fact525 q; have f11 := fact526 q
  have f12 := fact527 q; have f13 := fact528 q; have f14 := fact529 q; have f15 := fact530 q
  have f16 := fact531 q; have f17 := fact532 q; have f18 := fact489 p; have f19 := fact486 p
  have f20 := fact533 p; have f21 := fact517 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 2) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact492 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact534 n; have f7 := fact525 q
  have f8 := fact535 q; have f9 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 3) : False := by
  have f0 := fact490 h; have f1 := fact491 h; have f2 := fact480 h; have f3 := fact509 h
  have f4 := fact492 h; have f5 := fact481 h; have f6 := fact482 h; have f7 := fact496 h
  have f8 := fact536 n; have f9 := fact525 q; have f10 := fact526 q; have f11 := fact527 q
  have f12 := fact528 q; have f13 := fact529 q; have f14 := fact537 q; have f15 := fact538 q
  have f16 := fact532 q; have f17 := fact489 p; have f18 := fact539 p; have f19 := fact540 p
  have f20 := fact486 p; have f21 := fact533 p; have f22 := fact517 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p
    · exact cell_m10_0_1 h q p n
    · exact cell_m10_0_2 h q p
    · exact cell_m10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q p n
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q n
    · exact cell_m10_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p
    · exact cell_m10_2_1 h q p n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q p n
    · exact cell_m10_3_1 h q p n
    · exact cell_m10_3_2 h q p n
    · exact cell_m10_3_3 h q n

private theorem std_m10 {r : Register} (h : Frame r (-1) true 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m10_4_0 h p n
  · exact cell_m10_4_1 h q p n
  · exact cell_m10_4_2 h q p n
  · exact cell_m10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact548 q
  have f8 := fact549 q; have f9 := fact550 q; have f10 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact544 h; have f3 := fact545 h
  have f4 := fact546 h; have f5 := fact547 h; have f6 := fact552 n; have f7 := fact549 q
  have f8 := fact550 q; have f9 := fact553 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact545 h
  have f4 := fact546 h; have f5 := fact547 h; have f6 := fact554 h; have f7 := fact555 n
  have f8 := fact548 q; have f9 := fact549 q; have f10 := fact550 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact548 q
  have f8 := fact549 q; have f9 := fact550 q; have f10 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact544 h; have f5 := fact545 h; have f6 := fact546 h; have f7 := fact557 n
  have f8 := fact558 q; have f9 := fact559 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact560 h; have f1 := fact561 h; have f2 := fact552 n; have f3 := fact558 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact544 h; have f5 := fact545 h; have f6 := fact546 h; have f7 := fact560 h
  have f8 := fact562 n; have f9 := fact563 q; have f10 := fact558 q; have f11 := fact564 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact544 h; have f5 := fact545 h; have f6 := fact546 h; have f7 := fact560 h
  have f8 := fact565 n; have f9 := fact558 q; have f10 := fact559 p; have f11 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact556 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact566 q; have f7 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact556 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact566 q; have f7 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact556 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact555 n; have f7 := fact566 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact556 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact566 q; have f7 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact544 h; have f5 := fact545 h; have f6 := fact546 h; have f7 := fact557 n
  have f8 := fact567 q; have f9 := fact568 q; have f10 := fact559 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact569 n
  have f8 := fact570 q; have f9 := fact571 q; have f10 := fact567 q; have f11 := fact572 p
  have f12 := fact573 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact574 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact575 h
  have f8 := fact562 n; have f9 := fact576 n; have f10 := fact577 q; have f11 := fact578 q
  have f12 := fact567 q; have f13 := fact568 q; have f14 := fact572 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact565 n
  have f8 := fact570 q; have f9 := fact579 q; have f10 := fact551 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 0) : False := by
  have f0 := fact542 h; have f1 := fact543 h; have f2 := fact556 h; have f3 := fact544 h
  have f4 := fact545 h; have f5 := fact546 h; have f6 := fact547 h; have f7 := fact580 n
  have f8 := fact559 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 1) : False := by
  have f0 := fact541 h; have f1 := fact574 h; have f2 := fact542 h; have f3 := fact543 h
  have f4 := fact556 h; have f5 := fact544 h; have f6 := fact545 h; have f7 := fact546 h
  have f8 := fact547 h; have f9 := fact581 n; have f10 := fact582 n; have f11 := fact583 q
  have f12 := fact584 q; have f13 := fact585 q; have f14 := fact586 q; have f15 := fact587 q
  have f16 := fact588 q; have f17 := fact589 q; have f18 := fact590 q; have f19 := fact559 p
  have f20 := fact572 p; have f21 := fact591 p; have f22 := fact551 p; have f23 := fact592 p
  have f24 := fact593 p; have f25 := fact573 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 2) : False := by
  have f0 := fact541 h; have f1 := fact542 h; have f2 := fact543 h; have f3 := fact556 h
  have f4 := fact544 h; have f5 := fact545 h; have f6 := fact546 h; have f7 := fact547 h
  have f8 := fact594 n; have f9 := fact583 q; have f10 := fact595 q; have f11 := fact559 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 3) : False := by
  have f0 := fact541 h; have f1 := fact574 h; have f2 := fact542 h; have f3 := fact543 h
  have f4 := fact556 h; have f5 := fact544 h; have f6 := fact545 h; have f7 := fact546 h
  have f8 := fact547 h; have f9 := fact596 n; have f10 := fact597 q; have f11 := fact583 q
  have f12 := fact598 q; have f13 := fact599 p; have f14 := fact573 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q p
    · exact cell_m11_0_1 h q n
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q p n
    · exact cell_m11_1_1 h q n
    · exact cell_m11_1_2 h q n
    · exact cell_m11_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q p
    · exact cell_m11_2_1 h q p
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p n
    · exact cell_m11_3_1 h q p n
    · exact cell_m11_3_2 h q p n
    · exact cell_m11_3_3 h q p n

private theorem std_m11 {r : Register} (h : Frame r (-1) true 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m11_4_0 h p n
  · exact cell_m11_4_1 h q p n
  · exact cell_m11_4_2 h q p n
  · exact cell_m11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact604 h; have f5 := fact605 q; have f6 := fact606 q; have f7 := fact607 q
  have f8 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact604 h; have f5 := fact609 n; have f6 := fact607 q; have f7 := fact610 p
  have f8 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact604 h; have f5 := fact611 n; have f6 := fact605 q; have f7 := fact606 q
  have f8 := fact607 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact604 h; have f5 := fact605 q; have f6 := fact606 q; have f7 := fact607 q
  have f8 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact613 n; have f6 := fact614 q; have f7 := fact615 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact616 h; have f1 := fact617 h; have f2 := fact609 n; have f3 := fact614 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact618 h; have f1 := fact600 h; have f2 := fact601 h; have f3 := fact612 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact604 h; have f7 := fact616 h
  have f8 := fact619 n; have f9 := fact620 q; have f10 := fact614 q; have f11 := fact621 q
  have f12 := fact622 q; have f13 := fact615 p; have f14 := fact608 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact623 h; have f1 := fact600 h; have f2 := fact601 h; have f3 := fact612 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact616 h; have f7 := fact624 n
  have f8 := fact625 q; have f9 := fact626 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact627 q; have f6 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact600 h; have f1 := fact612 h; have f2 := fact602 h; have f3 := fact609 n
  have f4 := fact628 q; have f5 := fact627 q; have f6 := fact629 q; have f7 := fact608 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact611 n; have f6 := fact627 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact627 q; have f6 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact613 n; have f6 := fact630 q; have f7 := fact631 q
  have f8 := fact615 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact618 h; have f1 := fact600 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact632 n; have f5 := fact633 q; have f6 := fact634 q; have f7 := fact630 q
  have f8 := fact631 q; have f9 := fact615 p; have f10 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact619 n; have f5 := fact636 q; have f6 := fact630 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact600 h; have f1 := fact612 h; have f2 := fact602 h; have f3 := fact604 h
  have f4 := fact624 n; have f5 := fact637 q; have f6 := fact636 q; have f7 := fact630 q
  have f8 := fact608 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 0) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact604 h; have f6 := fact638 n; have f7 := fact615 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 1) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact604 h; have f6 := fact639 n; have f7 := fact640 q
  have f8 := fact641 q; have f9 := fact642 q; have f10 := fact643 q; have f11 := fact644 q
  have f12 := fact645 q; have f13 := fact646 q; have f14 := fact647 q; have f15 := fact648 q
  have f16 := fact615 p; have f17 := fact610 p; have f18 := fact626 p; have f19 := fact608 p
  have f20 := fact649 p; have f21 := fact650 p; have f22 := fact651 p; have f23 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 2) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact604 h; have f6 := fact652 n; have f7 := fact640 q
  have f8 := fact653 q; have f9 := fact615 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 3) : False := by
  have f0 := fact600 h; have f1 := fact601 h; have f2 := fact612 h; have f3 := fact654 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact604 h; have f7 := fact655 n
  have f8 := fact656 q; have f9 := fact640 q; have f10 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p
    · exact cell_m12_0_1 h q p n
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q p n
    · exact cell_m12_1_1 h q n
    · exact cell_m12_1_2 h q p n
    · exact cell_m12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p
    · exact cell_m12_2_1 h q p n
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p n
    · exact cell_m12_3_1 h q p n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q p n

private theorem std_m12 {r : Register} (h : Frame r (-1) true 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m12_4_0 h p n
  · exact cell_m12_4_1 h q p n
  · exact cell_m12_4_2 h q p n
  · exact cell_m12_4_3 h q p n

/-- **The elongated L entry of sign `+` against the translated slot** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true true := by
  intro r prev par sec h sign m lat
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact ⟨fun i hc h5 => case_p00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p12 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m12 ⟨h,m,lat⟩ hc h5⟩

end FLatticePaper.Tiles.LAltTestsOnePlus
