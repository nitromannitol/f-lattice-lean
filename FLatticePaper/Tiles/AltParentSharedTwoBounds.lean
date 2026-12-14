import FLatticePaper.Tiles.AltParentSharedBounds

/-! A point of the shared outer interface at a two exit belongs to one of its two common grandparents. -/

namespace FLatticePaper.Tiles.AltParentSharedTwoBounds

open CorrectedRegisterDiagram CorrectedLevelTests AltParentSharedFrame AltParentSharedBounds
open scoped AltParentSharedBounds

section
open FLatticePaper.Farey

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [
      height, horizontal, shape, block, orientation, Shape.probe, Shape.line, Probe.line,
      Line.fact, bias, displacement, oldOdd, oldEven, inSector, Fin.ext_iff, Prod.smul_mk,
      mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact1 {r : Register} (b0 : Frame false r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact2 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact3 {r : Register} (b0 : Frame false r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact4 {r : Register} (b0 : Frame false r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact5 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact6 {r : Register} (b0 : Frame false r 1 false 0) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤
      r.X - 1 + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact7 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact8 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < 0 ∨ 2 * (r.X - (1 + r.T) + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact9 {r : Register} (b0 : Outside false r 1 false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact10 {r : Register} (b0 : Inside false r 1 false 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact11 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.Y - 1 + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact12 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact13 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact14 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact15 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact16 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact17 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact18 {r : Register} (b0 : Inside false r 1 false 0 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact19 {r : Register} (b0 : Inside false r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact20 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact21 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact22 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact23 {r : Register} (b0 : Outside false r 1 false 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact25 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact26 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact27 {r : Register} (b0 : Outside false r 1 false 0 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact29 {r : Register} (b0 : Inside false r 1 false 0 1) :
    r.Y - 2 * r.T + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact30 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact31 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact32 {r : Register} (b0 : Frame false r 1 false 0) :
    0 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.Y - (r.M + 1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 2 0 0 0

private theorem fact33 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1) + 2 * r.n) ∨ r.Y - (2 * r.T + 1) + 2 * r.n -
      (r.M - 2 * r.T) < -1 ∨ r.X - (1 + r.T) + (-r.d + -r.n) + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) +
      (-r.d + -r.n) + 1 + r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact34 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) + 2 * r.n ∨ r.Y - (2 * r.T + 1) + 2 * r.n < r.M - 2 * r.T ∨
      r.X - (1 + r.T) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact35 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact36 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) + 2 * r.n ∨ 2 * (-1 + (r.n + r.d + (1 + r.T - r.X))) < 0 :=
      by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + 2 * r.n) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (r.n + r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 7

private theorem fact38 {r : Register} (b0 : Outside false r 1 false 0 4 2) :
    r.X ≤ 4 + (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact b0 0

private theorem fact39 {r : Register} (b0 : Frame false r 1 false 0) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact40 {r : Register} (b0 : Frame false r 1 false 0) :
    1 + r.T < r.X ∨ r.X < 1 + r.T ∨ r.M + r.Y ≤ 2 * r.T + 1 ∨ 2 * r.T + 1 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact41 {r : Register} (b0 : Outside false r 1 false 0 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact42 {r : Register} (b0 : Outside false r 1 false 0 3 2) :
    r.X < 1 + r.T ∨ r.Y < 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact43 {r : Register} (b0 : Outside false r 1 false 0 3 2) :
    r.X - (1 + r.T) < 1 ∨ r.M - 2 * r.T < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact44 {r : Register} (b0 : Outside false r 1 false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M - r.T - r.T + -1 + r.T)
      + r.d := by
  normalize_fact b0 4

private theorem fact45 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact46 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact47 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact48 {r : Register} (b0 : Outside false r 1 false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : Frame false r 1 false 0) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 *
      r.n < 2 * r.T ∨ r.M + (r.X - (r.M - r.T - r.T + -1 + r.T) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X -
      (r.M - r.T - r.T + -1 + r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact50 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact51 {r : Register} (b0 : Outside false r 1 false 0 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n) < 1 ∨ r.T < 1 -
      (r.X - (r.M - r.T - r.T + -1 + r.T) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact52 {r : Register} (b0 : Outside false r 1 false 0 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) < 1 ∨ 2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) := by
  normalize_fact b0 6

private theorem fact53 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact54 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M + 1) + (r.d + r.n) + 1 ≤
      0 ∨ r.M ≤ r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 2 3 0 0

private theorem fact55 {r : Register} (b0 : Frame false r 1 false 0) :
    r.T + r.n < r.X - (r.M - r.T - r.T + -1 + r.T) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) < r.T + r.n
      ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1)
      + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact56 {r : Register} (b0 : Outside false r 1 false 0 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact57 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -3 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact58 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact59 {r : Register} (b0 : Inside false r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact60 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact61 {r : Register} (b0 : Outside false r 1 false 0 4 3) :
    r.T - (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) < -1 ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact62 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact63 {r : Register} (b0 : Frame false r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact64 {r : Register} (b0 : Frame false r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact65 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact66 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact67 {r : Register} (b0 : Frame false r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact68 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact69 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact70 {r : Register} (b0 : Frame false r 1 false 1) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact71 {r : Register} (b0 : Frame false r 1 false 1) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - 1 + (-r.d + -r.n) ≤ 0 ∨ r.M ≤
      r.X - 1 + (-r.d + -r.n) := by
  normalize_fact gap b0 1 0 0 0

private theorem fact72 {r : Register} (b0 : Frame false r 1 false 1) :
    0 < r.Y - (2 * r.T + 1) + 2 * r.n ∨ r.Y - (2 * r.T + 1) + 2 * r.n < 0 ∨ r.X - (1 + r.T) +
      (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (1 + r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact73 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact74 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < 0 ∨ 2 * (r.X - (1 + r.T) + (-r.d + -r.n)) < 0 := by
  normalize_fact b0 5

private theorem fact75 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < 1 ∨ r.M - r.T - r.T < -(2 * (r.X - (1 + r.T) + (-r.d + -r.n)))
      := by
  normalize_fact b0 6

private theorem fact76 {r : Register} (b0 : Outside false r 1 false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : Outside false r 1 false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T - r.T + -1 + r.T) +
      (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact78 {r : Register} (b0 : Inside false r 1 false 1 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact79 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact80 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact81 {r : Register} (b0 : Inside false r 1 false 1 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact82 {r : Register} (b0 : Inside false r 1 false 1 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact83 {r : Register} (b0 : Inside false r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact84 {r : Register} (b0 : Frame false r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact85 {r : Register} (b0 : Frame false r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact86 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact87 {r : Register} (b0 : Outside false r 1 false 1 4 2) :
    r.X ≤ 4 + (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact89 {r : Register} (b0 : Outside false r 1 false 1 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact90 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) ∨ r.Y - (2 * r.T + 1) + (r.d - r.n) -
      (r.M - 2 * r.T) < -1 ∨ r.X - (1 + r.T) + r.d + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + r.d + 1 +
      r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact92 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) + (r.d - r.n) ∨ r.Y - (2 * r.T + 1) + (r.d - r.n) < r.M - 2
      * r.T ∨ r.X - (1 + r.T) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + r.d + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact93 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact94 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 7

private theorem fact95 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 3 ∨ 3 * (r.M - r.T - r.T) <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 8

private theorem fact96 {r : Register} (b0 : Outside false r 1 false 1 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d < 1 := by
  normalize_fact b0 5

private theorem fact97 {r : Register} (b0 : Inside false r 1 false 1 1) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact98 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (r.d - r.n) < 2 * r.T ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤ 1 ∨ r.M ≤ r.X -
      (r.M - r.T - r.T + -1 + r.T) + r.d - 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact99 {r : Register} (b0 : Outside false r 1 false 1 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) < 1 ∨ 2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) := by
  normalize_fact b0 6

private theorem fact100 {r : Register} (b0 : Inside false r 1 false 1 1) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact101 {r : Register} (b0 : Frame false r 1 false 1) :
    1 + r.T < r.X ∨ r.X < 1 + r.T ∨ r.M + r.Y ≤ 2 * r.T + 1 ∨ 2 * r.T + 1 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact102 {r : Register} (b0 : Outside false r 1 false 1 3 2) :
    r.X < 1 + r.T ∨ r.Y < 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Outside false r 1 false 1 3 2) :
    r.X - (1 + r.T) < 1 ∨ r.M - 2 * r.T < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : Outside false r 1 false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n < -2 ∨ -(2 * r.T) < r.X -
      (r.M - r.T - r.T + -1 + r.T) + (-r.d + -r.n) := by
  normalize_fact b0 3

private theorem fact105 {r : Register} (b0 : Outside false r 1 false 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact106 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact107 {r : Register} (b0 : Frame false r 1 false 1) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.Y - (r.M + 1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 ∨
      r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 2 0 0 0

private theorem fact108 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact109 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact110 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact111 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - r.T + r.n < r.X - r.T ∨ r.X - r.T < r.M - r.T + r.n ∨ r.Y - (r.M + 1) + (r.d + r.n) + 1 ≤
      0 ∨ r.M ≤ r.Y - (r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact gap b0 2 3 0 0

private theorem fact112 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 1 ∨ r.M - r.T - r.T <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 6

private theorem fact113 {r : Register} (b0 : Outside false r 1 false 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n)) < -1 ∨ r.X -
      (r.M - r.T - r.T + -1 + r.T) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact114 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -3 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact115 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -2 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact116 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact117 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact118 {r : Register} (b0 : Outside false r 1 false 1 4 3) :
    r.T - (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) < -1 ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact119 {r : Register} (b0 : Outside false r 1 false 1 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact120 {r : Register} (b0 : Inside false r 1 false 1 2) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact121 {r : Register} (b0 : Frame false r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact122 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact123 {r : Register} (b0 : Frame false r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact124 {r : Register} (b0 : Frame false r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact125 {r : Register} (b0 : Frame false r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact126 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact127 {r : Register} (b0 : Frame false r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact128 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact129 {r : Register} (b0 : Frame false r 1 false 2) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - 1 + (-r.d + -r.n) ≤ 0 ∨ r.M ≤
      r.X - 1 + (-r.d + -r.n) := by
  normalize_fact gap b0 1 0 0 0

private theorem fact130 {r : Register} (b0 : Frame false r 1 false 2) :
    0 < r.Y - (2 * r.T + 1) + 2 * r.n ∨ r.Y - (2 * r.T + 1) + 2 * r.n < 0 ∨ r.X - (1 + r.T) +
      (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (1 + r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact131 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact132 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < 0 ∨ 2 * (r.X - (1 + r.T) + (-r.d + -r.n)) < 0 := by
  normalize_fact b0 5

private theorem fact133 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < 1 ∨ r.M - r.T - r.T < -(2 * (r.X - (1 + r.T) + (-r.d + -r.n)))
      := by
  normalize_fact b0 6

private theorem fact134 {r : Register} (b0 : Outside false r 1 false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : Outside false r 1 false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T - r.T + -1 + r.T) +
      (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact136 {r : Register} (b0 : Inside false r 1 false 2 0) :
    0 ≤ r.Y - 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact137 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - 1 + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact139 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.X ≤ r.M + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact140 {r : Register} (b0 : Inside false r 1 false 2 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact141 {r : Register} (b0 : Inside false r 1 false 2 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact142 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Frame false r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact144 {r : Register} (b0 : Frame false r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact145 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact146 {r : Register} (b0 : Outside false r 1 false 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact147 {r : Register} (b0 : Outside false r 1 false 2 4 2) :
    r.X ≤ 4 + (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact b0 0

private theorem fact148 {r : Register} (b0 : Outside false r 1 false 2 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact150 {r : Register} (b0 : Frame false r 1 false 2) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y ≤ 1 ∨ r.M ≤ r.Y - 1 := by
  normalize_fact gap b0 0 2 0 0

private theorem fact151 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) ∨ r.Y - (2 * r.T + 1) + (r.d - r.n) -
      (r.M - 2 * r.T) < -1 ∨ r.X - (1 + r.T) + r.d + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + r.d + 1 +
      r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact152 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) + (r.d - r.n) ∨ r.Y - (2 * r.T + 1) + (r.d - r.n) < r.M - 2
      * r.T ∨ r.X - (1 + r.T) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + r.d + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact153 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact154 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 7

private theorem fact155 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 3 ∨ 3 * (r.M - r.T - r.T) <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 8

private theorem fact156 {r : Register} (b0 : Outside false r 1 false 2 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d < 1 := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Inside false r 1 false 2 1) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact158 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact159 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact160 {r : Register} (b0 : Frame false r 1 false 2) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (r.d - r.n) < 2 * r.T ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤ 1 ∨ r.M ≤ r.X -
      (r.M - r.T - r.T + -1 + r.T) + r.d - 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact161 {r : Register} (b0 : Outside false r 1 false 2 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) < 1 ∨ 2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) := by
  normalize_fact b0 6

private theorem fact162 {r : Register} (b0 : Frame false r 1 false 2) :
    1 + r.T < r.X ∨ r.X < 1 + r.T ∨ r.M + r.Y ≤ 2 * r.T + 1 ∨ 2 * r.T + 1 ≤ r.Y := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact163 {r : Register} (b0 : Outside false r 1 false 2 3 2) :
    r.X < 1 + r.T ∨ r.Y < 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact164 {r : Register} (b0 : Outside false r 1 false 2 3 2) :
    r.X - (1 + r.T) < 1 ∨ r.M - 2 * r.T < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 6

private theorem fact165 {r : Register} (b0 : Outside false r 1 false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n < -2 ∨ -(2 * r.T) < r.X -
      (r.M - r.T - r.T + -1 + r.T) + (-r.d + -r.n) := by
  normalize_fact b0 3

private theorem fact166 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact167 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 7

private theorem fact168 {r : Register} (b0 : Frame false r 1 false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact169 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact170 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1) + (r.d - r.n)) < 1 ∨ r.M - r.T - r.T <
      -(2 * (-1 + (-r.d + (1 + r.T - r.X)))) := by
  normalize_fact b0 6

private theorem fact171 {r : Register} (b0 : Outside false r 1 false 2 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n)) < -1 ∨ r.X -
      (r.M - r.T - r.T + -1 + r.T) + r.d < r.T + 1 := by
  normalize_fact b0 4

private theorem fact172 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact173 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact174 {r : Register} (b0 : Outside false r 1 false 2 4 3) :
    r.T - (r.X - (r.M - r.T - r.T + -1 + r.T) + -r.n) < -1 ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (r.d + r.n) < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact175 {r : Register} (b0 : Outside false r 1 false 2 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact176 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -1 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact177 {r : Register} (b0 : Inside false r 1 false 2 2) :
    0 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact178 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -4 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact179 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -2 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact180 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact181 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact182 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact183 {r : Register} (b0 : Frame false r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact184 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact185 {r : Register} (b0 : Frame false r 1 true 0) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤
      r.X - 1 + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact186 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact187 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < 0 ∨ 2 * (r.X - (1 + r.T) + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact188 {r : Register} (b0 : Outside false r 1 true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact189 {r : Register} (b0 : Inside false r 1 true 0 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact190 {r : Register} (b0 : Inside false r 1 true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact191 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact192 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact193 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact194 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact195 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact196 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact197 {r : Register} (b0 : Inside false r 1 true 0 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact198 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact199 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact200 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact201 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact202 {r : Register} (b0 : Outside false r 1 true 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact203 {r : Register} (b0 : Outside false r 1 true 0 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact204 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact205 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1)) ∨ r.Y - (2 * r.T + 1) - (r.M - 2 * r.T) < -1 ∨ r.X -
      (1 + r.T) + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 + r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact206 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ r.Y - (2 * r.T + 1) < r.M - 2 * r.T ∨ r.X - (1 + r.T) + 1
      ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact207 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ r.X - (1 + r.T) + r.n < r.M - r.T - r.T ∨ r.Y -
      (2 * r.T + 1) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact208 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ 2 * (-1 + (1 + r.T - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact209 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1)) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + r.T - r.X))) := by
  normalize_fact b0 7

private theorem fact210 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact211 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.X - r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact212 {r : Register} (b0 : Frame false r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact213 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact214 {r : Register} (b0 : Frame false r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact215 {r : Register} (b0 : Outside false r 1 true 0 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T) + 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact216 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact217 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact218 {r : Register} (b0 : Frame false r 1 true 0) :
    0 < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < 0 ∨ r.Y - 1 + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y
      - 1 + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0

private theorem fact219 {r : Register} (b0 : Outside false r 1 true 0 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : Outside false r 1 true 0 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact221 {r : Register} (b0 : Outside false r 1 true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M - r.T - r.T + -1 + r.T)
      + r.d := by
  normalize_fact b0 4

private theorem fact222 {r : Register} (b0 : Outside false r 1 true 0 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (2 * r.T - r.M) < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 4

private theorem fact223 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact224 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ 0 < r.Y - (2 * r.T + 1) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact225 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact226 {r : Register} (b0 : Outside false r 1 true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d := by
  normalize_fact b0 6

private theorem fact227 {r : Register} (b0 : Outside false r 1 true 0 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1)) < 1 ∨ r.T < 1 -
      (r.X - (r.M - r.T - r.T + -1 + r.T)) := by
  normalize_fact b0 6

private theorem fact228 {r : Register} (b0 : Outside false r 1 true 0 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact229 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact230 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - r.T < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M - r.T ∨ r.Y - (r.M + 1) + (-r.d - r.n) + 1 ≤
      -r.M ∨ 0 ≤ r.Y - (r.M + 1) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 2 3 0 (-1)

private theorem fact231 {r : Register} (b0 : Frame false r 1 true 0) :
    r.T < r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.n < r.T
      ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1)
      + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact232 {r : Register} (b0 : Outside false r 1 true 0 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) < 1 := by
  normalize_fact b0 5

private theorem fact233 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact234 {r : Register} (b0 : Outside false r 1 true 0 4 3) :
    r.T < r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (-r.d - r.n)
      < 1 := by
  normalize_fact b0 5

private theorem fact235 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact236 {r : Register} (b0 : Frame false r 1 true 0) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) < 2 * r.T ∨ r.M +
      (r.X - (r.M - r.T - r.T + -1 + r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact237 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -3 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact238 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact239 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact240 {r : Register} (b0 : Frame false r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact241 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact242 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact243 {r : Register} (b0 : Frame false r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact244 {r : Register} (b0 : Frame false r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact245 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact246 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact247 {r : Register} (b0 : Frame false r 1 true 1) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤
      r.X - 1 + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact248 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact249 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < 0 ∨ 2 * (r.X - (1 + r.T) + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact250 {r : Register} (b0 : Outside false r 1 true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact251 {r : Register} (b0 : Inside false r 1 true 1 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact252 {r : Register} (b0 : Inside false r 1 true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact253 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact254 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact255 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact256 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact257 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact258 {r : Register} (b0 : Inside false r 1 true 1 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact259 {r : Register} (b0 : Inside false r 1 true 1 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact260 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact261 {r : Register} (b0 : Frame false r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact262 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact263 {r : Register} (b0 : Outside false r 1 true 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact264 {r : Register} (b0 : Outside false r 1 true 1 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact265 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact266 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1)) ∨ r.Y - (2 * r.T + 1) - (r.M - 2 * r.T) < -1 ∨ r.X -
      (1 + r.T) + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 + r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact267 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ r.Y - (2 * r.T + 1) < r.M - 2 * r.T ∨ r.X - (1 + r.T) + 1
      ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact268 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ r.X - (1 + r.T) + r.n < r.M - r.T - r.T ∨ r.Y -
      (2 * r.T + 1) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact269 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ 2 * (-1 + (1 + r.T - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact270 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1)) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + r.T - r.X))) := by
  normalize_fact b0 7

private theorem fact271 {r : Register} (b0 : Inside false r 1 true 1 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact272 {r : Register} (b0 : Inside false r 1 true 1 0) :
    r.X - r.T + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact273 {r : Register} (b0 : Inside false r 1 true 1 1) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact274 {r : Register} (b0 : Outside false r 1 true 1 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T) + 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact275 {r : Register} (b0 : Frame false r 1 true 1) :
    0 < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < 0 ∨ r.Y - 1 + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y
      - 1 + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0

private theorem fact276 {r : Register} (b0 : Outside false r 1 true 1 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact277 {r : Register} (b0 : Outside false r 1 true 1 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 5

private theorem fact278 {r : Register} (b0 : Outside false r 1 true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M - r.T - r.T + -1 + r.T)
      + r.d := by
  normalize_fact b0 4

private theorem fact279 {r : Register} (b0 : Outside false r 1 true 1 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (2 * r.T - r.M) < 2 * r.T + 1 - r.Y := by
  normalize_fact b0 4

private theorem fact280 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ 0 < r.Y - (2 * r.T + 1) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact281 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact282 {r : Register} (b0 : Outside false r 1 true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d := by
  normalize_fact b0 6

private theorem fact283 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact284 {r : Register} (b0 : Outside false r 1 true 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1)) < 1 ∨ r.T < 1 -
      (r.X - (r.M - r.T - r.T + -1 + r.T)) := by
  normalize_fact b0 6

private theorem fact285 {r : Register} (b0 : Outside false r 1 true 1 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Inside false r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact287 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - r.T < r.X - r.T + r.n ∨ r.X - r.T + r.n < r.M - r.T ∨ r.Y - (r.M + 1) + (-r.d - r.n) + 1 ≤
      -r.M ∨ 0 ≤ r.Y - (r.M + 1) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 2 3 0 (-1)

private theorem fact288 {r : Register} (b0 : Frame false r 1 true 1) :
    r.T < r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.n < r.T
      ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1)
      + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact289 {r : Register} (b0 : Outside false r 1 true 1 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) < 1 := by
  normalize_fact b0 5

private theorem fact290 {r : Register} (b0 : Inside false r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact291 {r : Register} (b0 : Inside false r 1 true 1 2) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact292 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) < 2 * r.T ∨ r.M +
      (r.X - (r.M - r.T - r.T + -1 + r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact293 {r : Register} (b0 : Inside false r 1 true 1 2) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact294 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact295 {r : Register} (b0 : Outside false r 1 true 1 4 3) :
    r.T < r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (-r.d - r.n)
      < 1 := by
  normalize_fact b0 5

private theorem fact296 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact297 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact298 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact299 {r : Register} (b0 : Frame false r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact300 {r : Register} (b0 : Frame false r 1 true 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X - 1 + r.d ≤ 0 ∨ r.M ≤
      r.X - 1 + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact301 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact302 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < 0 ∨ 2 * (r.X - (1 + r.T) + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact303 {r : Register} (b0 : Inside false r 1 true 2 0) :
    0 ≤ r.Y - 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact304 {r : Register} (b0 : Inside false r 1 true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact305 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact306 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact307 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact308 {r : Register} (b0 : Inside false r 1 true 2 1) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact309 {r : Register} (b0 : Inside false r 1 true 2 1) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact310 {r : Register} (b0 : Inside false r 1 true 2 1) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact311 {r : Register} (b0 : Frame false r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact312 {r : Register} (b0 : Frame false r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact313 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact314 {r : Register} (b0 : Outside false r 1 true 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact315 {r : Register} (b0 : Frame false r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact316 {r : Register} (b0 : Outside false r 1 true 2 4 3) :
    r.T ≤ 4 + (r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact317 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact318 {r : Register} (b0 : Outside false r 1 true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact319 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact320 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - 2 * r.T < 1 + (r.Y - (2 * r.T + 1)) ∨ r.Y - (2 * r.T + 1) - (r.M - 2 * r.T) < -1 ∨ r.X -
      (1 + r.T) + 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 + r.T := by
  normalize_fact gap b0 3 1 (-1) 0

private theorem fact321 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ r.Y - (2 * r.T + 1) < r.M - 2 * r.T ∨ r.X - (1 + r.T) + 1
      ≤ 0 ∨ r.M ≤ r.X - (1 + r.T) + 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact322 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - r.T - r.T < r.X - (1 + r.T) + (r.d + -r.n) ∨ r.X - (1 + r.T) + (r.d + -r.n) < r.M - r.T -
      r.T ∨ r.Y - (2 * r.T + 1) + 2 * r.d + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + 2 * r.d + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact323 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M - 2 * r.T < r.Y - (2 * r.T + 1) ∨ 2 * (-1 + (1 + r.T - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact324 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M - 2 * r.T - (r.Y - (2 * r.T + 1)) < 2 ∨ 2 * (r.M - r.T - r.T) <
      -(2 * (-1 + (1 + r.T - r.X))) := by
  normalize_fact b0 7

private theorem fact325 {r : Register} (b0 : Inside false r 1 true 2 0) :
    r.Y ≤ r.M + 1 := by
  normalize_fact b0 1 0

private theorem fact326 {r : Register} (b0 : Inside false r 1 true 2 0) :
    r.X - r.T + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact327 {r : Register} (b0 : Frame false r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact328 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact329 {r : Register} (b0 : Outside false r 1 true 2 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + r.n < 1 ∨ 2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) +
      (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact330 {r : Register} (b0 : Frame false r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact331 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact332 {r : Register} (b0 : Frame false r 1 true 2) :
    0 < r.X - r.T + r.n ∨ r.X - r.T + r.n < 0 ∨ r.Y - 1 + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - 1 +
      (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0

private theorem fact333 {r : Register} (b0 : Frame false r 1 true 2) :
    0 < r.X - (1 + r.T) + r.n ∨ r.X - (1 + r.T) + r.n < 0 ∨ r.Y - (2 * r.T + 1) + (-r.d - r.n) ≤
      -r.M ∨ 0 ≤ r.Y - (2 * r.T + 1) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 (-1)

private theorem fact334 {r : Register} (b0 : Outside false r 1 true 2 3 2) :
    r.X - (1 + r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact335 {r : Register} (b0 : Outside false r 1 true 2 3 2) :
    r.X - (1 + r.T) + r.n < 0 ∨ 0 < r.n + r.d + (2 * r.T + 1 - r.Y) := by
  normalize_fact b0 5

private theorem fact336 {r : Register} (b0 : Outside false r 1 true 2 3 2) :
    r.X - (1 + r.T) + r.n < 1 ∨ r.M - 2 * r.T < r.n + r.d + (2 * r.T + 1 - r.Y) := by
  normalize_fact b0 6

private theorem fact337 {r : Register} (b0 : Outside false r 1 true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < -1 ∨ -r.T < r.X - (r.M - r.T - r.T + -1 + r.T)
      + r.d := by
  normalize_fact b0 4

private theorem fact338 {r : Register} (b0 : Outside false r 1 true 2 4 2) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact339 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + (r.d + -r.n)) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) + 2
      * r.d + 2 := by
  normalize_fact b0 6

private theorem fact340 {r : Register} (b0 : Outside false r 1 true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) < 1 ∨ r.T < r.X - (r.M - r.T - r.T + -1 + r.T) +
      r.d := by
  normalize_fact b0 6

private theorem fact341 {r : Register} (b0 : Frame false r 1 true 2) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) < 2 * r.T ∨ r.M +
      (r.X - (r.M - r.T - r.T + -1 + r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact342 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + (r.d + -r.n)) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (2 * r.T + 1) + 2 * r.d + 2 := by
  normalize_fact b0 7

private theorem fact343 {r : Register} (b0 : Outside false r 1 true 2 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T) + 1)) < 1 ∨ r.T < 1 -
      (r.X - (r.M - r.T - r.T + -1 + r.T)) := by
  normalize_fact b0 6

private theorem fact344 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact345 {r : Register} (b0 : Inside false r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact346 {r : Register} (b0 : Frame false r 1 true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact347 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - r.T < r.X - r.T + (r.d + -r.n) ∨ r.X - r.T + (r.d + -r.n) < r.M - r.T ∨ r.Y - (r.M + 1) +
      2 * r.d + 1 ≤ 0 ∨ r.M ≤ r.Y - (r.M + 1) + 2 * r.d + 1 := by
  normalize_fact gap b0 2 3 0 0

private theorem fact348 {r : Register} (b0 : Frame false r 1 true 2) :
    r.T < r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      (r.d + -r.n) < r.T ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y -
      (-2 + (r.M - 2 * r.T) + 1) + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact349 {r : Register} (b0 : Outside false r 1 true 2 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T) + 1) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) < 1 := by
  normalize_fact b0 5

private theorem fact350 {r : Register} (b0 : Inside false r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact351 {r : Register} (b0 : Inside false r 1 true 2 2) :
    -1 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact352 {r : Register} (b0 : Outside false r 1 true 2 4 3) :
    r.T - (r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n)) < -1 ∨ r.Y -
      (-2 + (r.M - 2 * r.T) + 1) + 2 * r.d < 2 * r.T + 1 := by
  normalize_fact b0 4

private theorem fact353 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact354 {r : Register} (b0 : Inside false r 1 true 2 2) :
    -2 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact355 {r : Register} (b0 : Inside false r 1 true 2 2) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact356 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact357 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact358 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact359 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact360 {r : Register} (b0 : Frame false r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact361 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact362 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X -
      (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact363 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.X -
      (r.T + r.T + -1) + r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.X - (r.T + r.T + -1) + r.d + 2 * r.T :=
      by
  normalize_fact gap b0 3 0 2 1

private theorem fact364 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact365 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact366 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 3 ∨ 3 * (r.M - r.T - r.T) < 2 *
      (r.X - (r.T + r.T + -1) + r.d) := by
  normalize_fact b0 8

private theorem fact367 {r : Register} (b0 : Outside false r (-1) false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -3 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + 3 * r.T := by
  normalize_fact b0 2

private theorem fact368 {r : Register} (b0 : Outside false r (-1) false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -1 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + r.T := by
  normalize_fact b0 4

private theorem fact369 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact370 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact371 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact372 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact373 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact374 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact375 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact376 {r : Register} (b0 : Outside false r (-1) false 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact377 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact378 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact379 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact380 {r : Register} (b0 : Outside false r (-1) false 0 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 0

private theorem fact381 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact382 {r : Register} (b0 : Frame false r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact383 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact384 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.M + r.n < r.X ∨ r.X < r.M + r.n ∨ r.Y + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact385 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.Y + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact386 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    0 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact387 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact388 {r : Register} (b0 : Outside false r (-1) false 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact389 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact390 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.M < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < r.M ∨ r.X + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X + (-r.d + -r.n)
      := by
  normalize_fact gap b0 0 1 0 0

private theorem fact391 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact392 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 *
      r.n < 2 * r.T ∨ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact393 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) < 1 :=
      by
  normalize_fact b0 5

private theorem fact394 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T) + 2 * r.n) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact395 {r : Register} (b0 : Outside false r (-1) false 0 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n) < 1 ∨ r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact396 {r : Register} (b0 : Frame false r (-1) false 0) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.Y - (-2 + r.M + 1) + (r.d - r.n) < 0 ∨ r.X - r.T +
      r.d ≤ 0 ∨ r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 2 0 0 0

private theorem fact397 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.Y - (-2 + 2 * r.T) + 2 * r.n < r.M - 2 * r.T
      ∨ r.M + (r.X - (r.T + r.T + -1) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - (r.T + r.T + -1) +
      (-r.d + -r.n) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact398 {r : Register} (b0 : Outside false r (-1) false 0 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact399 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact400 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact401 {r : Register} (b0 : Outside false r (-1) false 0 3 3) :
    r.M - r.T - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact402 {r : Register} (b0 : Outside false r (-1) false 0 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + -r.n) < -1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (-2 + 2 * r.T) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact403 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact404 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T) + 2 * r.n) < -1 ∨ r.T - (r.M - r.T) < 2 *
      (1 - (r.X - (r.T + r.T + -1) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact405 {r : Register} (b0 : Outside false r (-1) false 0 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ∨ 0 < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact406 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -1 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact407 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact408 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact409 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.T < r.X ∨ r.X < r.T ∨ r.M + r.Y ≤ -2 + r.M + 1 ∨ -2 + r.M + 1 ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact410 {r : Register} (b0 : Outside false r (-1) false 0 4 2) :
    r.X < r.T + r.T + -1 + (1 - r.T + 1) ∨ 2 + r.Y < r.M - 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact411 {r : Register} (b0 : Outside false r (-1) false 0 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) := by
  normalize_fact b0 0

private theorem fact412 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact413 {r : Register} (b0 : Outside false r (-1) false 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact414 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    1 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ r.M - r.T := by
  normalize_fact b0 0 6

private theorem fact415 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact416 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact417 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact418 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact419 {r : Register} (b0 : Frame false r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact420 {r : Register} (b0 : Frame false r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact421 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact422 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact423 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact424 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M + r.n < r.X ∨ r.X < r.M + r.n ∨ r.Y + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact425 {r : Register} (b0 : Frame false r (-1) false 1) :
    1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.X - (r.T + r.T + -1)
      + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact426 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M - r.T - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T - r.T + r.n
      ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 2 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact427 {r : Register} (b0 : Outside false r (-1) false 1 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 0 ∨ 0 < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact428 {r : Register} (b0 : Outside false r (-1) false 1 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + (-r.d + -r.n) :=
      by
  normalize_fact b0 7

private theorem fact429 {r : Register} (b0 : Outside false r (-1) false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact430 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact431 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact432 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact433 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -3 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact434 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -2 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact435 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact436 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact437 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact438 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact439 {r : Register} (b0 : Frame false r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact440 {r : Register} (b0 : Outside false r (-1) false 1 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact441 {r : Register} (b0 : Outside false r (-1) false 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact442 {r : Register} (b0 : Outside false r (-1) false 1 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 0

private theorem fact443 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact444 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 0 1 0 0

private theorem fact445 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact446 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (r.d - r.n) < 2 * r.T ∨ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact447 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) < -2 ∨ -(2 * (r.M - r.T - r.T)) < 2 *
      (1 - (r.X - (r.T + r.T + -1) + r.d)) := by
  normalize_fact b0 3

private theorem fact448 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact449 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    0 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact451 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact452 {r : Register} (b0 : Outside false r (-1) false 1 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) := by
  normalize_fact b0 0

private theorem fact453 {r : Register} (b0 : Outside false r (-1) false 1 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact454 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact455 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact456 {r : Register} (b0 : Outside false r (-1) false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n < 0 ∨ 0 < r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) := by
  normalize_fact b0 5

private theorem fact457 {r : Register} (b0 : Outside false r (-1) false 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact458 {r : Register} (b0 : Outside false r (-1) false 1 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) < 1 ∨ 2 * r.T < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact459 {r : Register} (b0 : Outside false r (-1) false 1 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact460 {r : Register} (b0 : Outside false r (-1) false 1 3 3) :
    r.M - r.T - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact461 {r : Register} (b0 : Outside false r (-1) false 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n < -2 ∨ -(2 * r.T) < r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) := by
  normalize_fact b0 3

private theorem fact462 {r : Register} (b0 : Outside false r (-1) false 1 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + -r.n) < -1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (-2 + 2 * r.T) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact463 {r : Register} (b0 : Outside false r (-1) false 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) < 4 ∨ 4 * r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact b0 9

private theorem fact464 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact465 {r : Register} (b0 : Outside false r (-1) false 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) < 1 ∨ r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact466 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -1 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact467 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact468 {r : Register} (b0 : Frame false r (-1) false 1) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.Y - (-2 + r.M + 1) + 2 * r.n < 0 ∨ r.X - r.T +
      (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 2 0 0 (-1)

private theorem fact469 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.T < r.X ∨ r.X < r.T ∨ r.M + r.Y ≤ -2 + r.M + 1 ∨ -2 + r.M + 1 ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact470 {r : Register} (b0 : Outside false r (-1) false 1 4 2) :
    r.X < r.T + r.T + -1 + (1 - r.T + 1) ∨ 2 + r.Y < r.M - 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact471 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact472 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact473 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < r.M -
      2 * r.T ∨ r.X - (r.T + r.T + -1) + r.d ≤ 1 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d - 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact474 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact475 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact476 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact477 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact478 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact479 {r : Register} (b0 : Frame false r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact480 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact481 {r : Register} (b0 : Frame false r (-1) false 2) :
    1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 ∨ r.X - (r.T + r.T + -1)
      + (-r.d + -r.n) + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + (-r.d + -r.n) + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact482 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 0 ∨ 0 < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact483 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + (-r.d + -r.n) :=
      by
  normalize_fact b0 7

private theorem fact484 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    0 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact485 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    0 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact486 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X ≤ r.M + r.n := by
  normalize_fact b0 3 0

private theorem fact487 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact488 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    0 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact489 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact490 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact491 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact492 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact493 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact494 {r : Register} (b0 : Outside false r (-1) false 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact495 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact496 {r : Register} (b0 : Outside false r (-1) false 2 4 2) :
    r.X ≤ 4 + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 0

private theorem fact497 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact498 {r : Register} (b0 : Outside false r (-1) false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Frame false r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact500 {r : Register} (b0 : Frame false r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact501 {r : Register} (b0 : Frame false r (-1) false 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact502 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact503 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.M < r.Y + (r.d - r.n) ∨ r.Y + (r.d - r.n) < r.M ∨ r.X + r.d ≤ 0 ∨ r.M ≤ r.X + r.d := by
  normalize_fact gap b0 0 1 0 0

private theorem fact504 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact505 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (r.d - r.n) < 2 * r.T ∨ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact506 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) < -2 ∨ -(2 * (r.M - r.T - r.T)) < 2 *
      (1 - (r.X - (r.T + r.T + -1) + r.d)) := by
  normalize_fact b0 3

private theorem fact507 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact508 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.Y + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact509 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact510 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact511 {r : Register} (b0 : Outside false r (-1) false 2 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) := by
  normalize_fact b0 0

private theorem fact512 {r : Register} (b0 : Outside false r (-1) false 2 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + -r.n) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact513 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact514 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact515 {r : Register} (b0 : Outside false r (-1) false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n < 0 ∨ 0 < r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) := by
  normalize_fact b0 5

private theorem fact516 {r : Register} (b0 : Outside false r (-1) false 2 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) < 2 ∨ 2 * r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact517 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.M + r.n < r.X ∨ r.X < r.M + r.n ∨ r.Y + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact518 {r : Register} (b0 : Outside false r (-1) false 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact519 {r : Register} (b0 : Outside false r (-1) false 2 3 3) :
    r.M - r.T - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact520 {r : Register} (b0 : Outside false r (-1) false 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n < -2 ∨ -(2 * r.T) < r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) := by
  normalize_fact b0 3

private theorem fact521 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -2 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact522 {r : Register} (b0 : Outside false r (-1) false 2 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + -r.n) < -1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (-2 + 2 * r.T) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact523 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact524 {r : Register} (b0 : Outside false r (-1) false 2 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n)) < 1 ∨ r.T < r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact525 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact526 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.T < r.X ∨ r.X < r.T ∨ r.M + r.Y ≤ -2 + r.M + 1 ∨ -2 + r.M + 1 ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact527 {r : Register} (b0 : Outside false r (-1) false 2 4 2) :
    r.X < r.T + r.T + -1 + (1 - r.T + 1) ∨ 2 + r.Y < r.M - 2 * r.T + 1 := by
  normalize_fact b0 5

private theorem fact528 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    0 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact529 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < r.M -
      2 * r.T ∨ r.X - (r.T + r.T + -1) + r.d ≤ 1 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d - 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact530 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact531 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact532 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -4 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact533 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -1 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact534 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -2 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact535 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact536 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact537 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact538 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact539 {r : Register} (b0 : Frame false r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact540 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X -
      (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact541 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.X -
      (r.T + r.T + -1) + r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.X - (r.T + r.T + -1) + r.d + 2 * r.T :=
      by
  normalize_fact gap b0 3 0 2 1

private theorem fact542 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact543 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact544 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 3 ∨ 3 * (r.M - r.T - r.T) < 2 *
      (r.X - (r.T + r.T + -1) + r.d) := by
  normalize_fact b0 8

private theorem fact545 {r : Register} (b0 : Outside false r (-1) true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact546 {r : Register} (b0 : Outside false r (-1) true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -1 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + r.T := by
  normalize_fact b0 4

private theorem fact547 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact548 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact549 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact550 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    -4 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(4 * (r.M - r.T)) :=
      by
  normalize_fact b0 0 1

private theorem fact551 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact552 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact553 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact554 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact555 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact556 {r : Register} (b0 : Frame false r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact557 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact558 {r : Register} (b0 : Outside false r (-1) true 0 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1))) := by
  normalize_fact b0 0

private theorem fact559 {r : Register} (b0 : Outside false r (-1) true 0 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact560 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact561 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact562 {r : Register} (b0 : Frame false r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact563 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact564 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.n ∨ r.X - (r.T + r.T + -1) + r.n < r.M - r.T - r.T
      ∨ r.M + (r.Y - (-2 + 2 * r.T) + (-r.d - r.n)) ≤ 2 ∨ 2 ≤ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) :=
      by
  normalize_fact gap b0 3 3 0 (-1)

private theorem fact565 {r : Register} (b0 : Outside false r (-1) true 0 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n) := by
  normalize_fact b0 0

private theorem fact566 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact567 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact568 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact569 {r : Register} (b0 : Frame false r (-1) true 0) :
    0 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact570 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) < 2 * r.T ∨ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact gap b0 4 1 0 0

private theorem fact571 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.X - (r.T + r.T + -1) < 1 := by
  normalize_fact b0 5

private theorem fact572 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 6

private theorem fact573 {r : Register} (b0 : Outside false r (-1) true 0 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1))) < 1 ∨ r.T < r.X - (r.T + r.T + -1 + (1 - r.T + 1))
      + 1 := by
  normalize_fact b0 6

private theorem fact574 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact575 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact576 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact577 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact578 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.Y - (-2 + 2 * r.T) < r.M - 2 * r.T ∨ r.M +
      (r.X - (r.T + r.T + -1)) ≤ 1 ∨ 1 ≤ r.X - (r.T + r.T + -1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact579 {r : Register} (b0 : Outside false r (-1) true 0 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n) < 1 ∨ 2 * r.T < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact580 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact581 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (-2 + 2 * r.T) + 2 * r.d
      := by
  normalize_fact b0 7

private theorem fact582 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact583 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact584 {r : Register} (b0 : Outside false r (-1) true 0 3 3) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.n ∨ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact585 {r : Register} (b0 : Outside false r (-1) true 0 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + r.n) < 1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (-2 + 2 * r.T) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact586 {r : Register} (b0 : Outside false r (-1) true 0 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -3 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + 3 * r.T := by
  normalize_fact b0 2

private theorem fact587 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact588 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < -1 ∨ r.T - (r.M - r.T) < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 4

private theorem fact589 {r : Register} (b0 : Outside false r (-1) true 0 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ 0 < r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact b0 5

private theorem fact590 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact591 {r : Register} (b0 : Outside false r (-1) true 0 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) < -1 ∨ 2 * r.d < -2 + (r.M - 2 * r.T + 1)
      - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact592 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact593 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    r.Y ≤ r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact594 {r : Register} (b0 : Outside false r (-1) true 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact595 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -4 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact596 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact597 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact598 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact599 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact600 {r : Register} (b0 : Frame false r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact601 {r : Register} (b0 : Frame false r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact602 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact603 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact604 {r : Register} (b0 : Frame false r (-1) true 1) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X -
      (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact605 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.X -
      (r.T + r.T + -1) + r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.X - (r.T + r.T + -1) + r.d + 2 * r.T :=
      by
  normalize_fact gap b0 3 0 2 1

private theorem fact606 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact607 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact608 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 3 ∨ 3 * (r.M - r.T - r.T) < 2 *
      (r.X - (r.T + r.T + -1) + r.d) := by
  normalize_fact b0 8

private theorem fact609 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact610 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -3 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + 3 * r.T := by
  normalize_fact b0 2

private theorem fact611 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -1 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + r.T := by
  normalize_fact b0 4

private theorem fact612 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact613 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact614 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact615 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact616 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact617 {r : Register} (b0 : Frame false r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact618 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact619 {r : Register} (b0 : Outside false r (-1) true 1 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1))) := by
  normalize_fact b0 0

private theorem fact620 {r : Register} (b0 : Outside false r (-1) true 1 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact621 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M < r.X + r.n ∨ r.X + r.n < r.M ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) := by
  normalize_fact gap b0 0 3 0 0

private theorem fact622 {r : Register} (b0 : Outside false r (-1) true 1 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n) := by
  normalize_fact b0 0

private theorem fact623 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact624 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    0 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact625 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact626 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact627 {r : Register} (b0 : Frame false r (-1) true 1) :
    0 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact628 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) < 2 * r.T ∨ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact gap b0 4 1 0 0

private theorem fact629 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.X - (r.T + r.T + -1) < 1 := by
  normalize_fact b0 5

private theorem fact630 {r : Register} (b0 : Outside false r (-1) true 1 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1))) < 1 ∨ r.T < r.X - (r.T + r.T + -1 + (1 - r.T + 1))
      + 1 := by
  normalize_fact b0 6

private theorem fact631 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact632 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.Y - (-2 + 2 * r.T) < r.M - 2 * r.T ∨ r.M +
      (r.X - (r.T + r.T + -1)) ≤ 1 ∨ 1 ≤ r.X - (r.T + r.T + -1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact633 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 6

private theorem fact634 {r : Register} (b0 : Outside false r (-1) true 1 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n) < 1 ∨ 2 * r.T < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact635 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact636 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact637 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (-2 + 2 * r.T) + 2 * r.d
      := by
  normalize_fact b0 7

private theorem fact638 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.n ∨ r.X - (r.T + r.T + -1) + r.n < r.M - r.T - r.T
      ∨ r.M + (r.Y - (-2 + 2 * r.T) + (-r.d - r.n)) ≤ 2 ∨ 2 ≤ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) :=
      by
  normalize_fact gap b0 3 3 0 (-1)

private theorem fact639 {r : Register} (b0 : Outside false r (-1) true 1 3 3) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.n ∨ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact640 {r : Register} (b0 : Outside false r (-1) true 1 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + r.n) < 1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (-2 + 2 * r.T) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact641 {r : Register} (b0 : Outside false r (-1) true 1 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -2 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + 2 * r.T := by
  normalize_fact b0 3

private theorem fact642 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact643 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact644 {r : Register} (b0 : Outside false r (-1) true 1 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < -1 ∨ r.T - (r.M - r.T) < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 4

private theorem fact645 {r : Register} (b0 : Outside false r (-1) true 1 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ 0 < r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact b0 5

private theorem fact646 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact647 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact648 {r : Register} (b0 : Outside false r (-1) true 1 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) < -1 ∨ 2 * r.d < -2 + (r.M - 2 * r.T + 1)
      - r.Y + 2 * r.T := by
  normalize_fact b0 4

private theorem fact649 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact650 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact651 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact652 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact653 {r : Register} (b0 : Frame false r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact654 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.X -
      (r.T + r.T + -1) + r.d + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1) + r.d + r.T := by
  normalize_fact gap b0 3 0 1 0

private theorem fact655 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.X -
      (r.T + r.T + -1) + r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.X - (r.T + r.T + -1) + r.d + 2 * r.T :=
      by
  normalize_fact gap b0 3 0 2 1

private theorem fact656 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact657 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 ∨ r.M - r.T - r.T < r.X - (r.T + r.T + -1) + r.d := by
  normalize_fact b0 7

private theorem fact658 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 3 ∨ 3 * (r.M - r.T - r.T) < 2 *
      (r.X - (r.T + r.T + -1) + r.d) := by
  normalize_fact b0 8

private theorem fact659 {r : Register} (b0 : Outside false r (-1) true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact660 {r : Register} (b0 : Outside false r (-1) true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -3 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + 3 * r.T := by
  normalize_fact b0 2

private theorem fact661 {r : Register} (b0 : Outside false r (-1) true 2 4 0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) < -1 ∨ r.d < r.T + r.T + -1 + (1 - r.T + 1) - r.X
      + r.T := by
  normalize_fact b0 4

private theorem fact662 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    0 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact663 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) ≤ r.M := by
  normalize_fact b0 3 0

private theorem fact664 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact665 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact666 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact667 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact668 {r : Register} (b0 : Frame false r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact669 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact670 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact671 {r : Register} (b0 : Outside false r (-1) true 2 4 1) :
    2 * r.T ≤ 4 + (r.Y - (-2 + (r.M - 2 * r.T + 1))) := by
  normalize_fact b0 0

private theorem fact672 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact673 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact674 {r : Register} (b0 : Outside false r (-1) true 2 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact675 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact676 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact677 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact678 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact679 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M < r.X + (r.d + -r.n) ∨ r.X + (r.d + -r.n) < r.M ∨ r.Y + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y + 2 * r.d :=
      by
  normalize_fact gap b0 0 3 0 0

private theorem fact680 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n)
      < r.M - r.T - r.T ∨ r.Y - (-2 + 2 * r.T) + 2 * r.d ≤ 2 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d
      - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact681 {r : Register} (b0 : Outside false r (-1) true 2 4 3) :
    r.T ≤ 4 + (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact682 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.Y ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact683 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    0 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact684 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact685 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M < r.Y ∨ r.Y < r.M ∨ r.X ≤ 0 ∨ r.M ≤ r.X := by
  normalize_fact gap b0 0 1 0 0

private theorem fact686 {r : Register} (b0 : Frame false r (-1) true 2) :
    0 < r.X - (r.T + r.T + -1) + r.n ∨ r.X - (r.T + r.T + -1) + r.n < 0 ∨ r.Y - (-2 + 2 * r.T) +
      (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact687 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) < 2 * r.T ∨ r.X -
      (r.T + r.T + -1 + (1 - r.T + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact gap b0 4 1 0 0

private theorem fact688 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.X - (r.T + r.T + -1) < 1 := by
  normalize_fact b0 5

private theorem fact689 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < 1 ∨ r.M - r.T - r.T < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 6

private theorem fact690 {r : Register} (b0 : Outside false r (-1) true 2 4 1) :
    2 * r.T - (r.Y - (-2 + (r.M - 2 * r.T + 1))) < 1 ∨ r.T < r.X - (r.T + r.T + -1 + (1 - r.T + 1))
      + 1 := by
  normalize_fact b0 6

private theorem fact691 {r : Register} (b0 : Frame false r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact692 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) ∨ r.Y - (-2 + 2 * r.T) < r.M - 2 * r.T ∨ r.M +
      (r.X - (r.T + r.T + -1)) ≤ 1 ∨ 1 ≤ r.X - (r.T + r.T + -1) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact693 {r : Register} (b0 : Outside false r (-1) true 2 4 3) :
    r.T - (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n)) < 2 ∨ 2 * (2 * r.T) < r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact694 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact695 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n < 0 ∨ 0 < r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact696 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact697 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact698 {r : Register} (b0 : Outside false r (-1) true 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact699 {r : Register} (b0 : Outside false r (-1) true 2 3 3) :
    r.M - r.T - r.T < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.Y - (-2 + 2 * r.T) + 2 * r.d < 2 :=
      by
  normalize_fact b0 5

private theorem fact700 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact701 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    -4 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(4 * (r.M - r.T)) :=
      by
  normalize_fact b0 0 1

private theorem fact702 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    -1 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact703 {r : Register} (b0 : Outside false r (-1) true 2 3 3) :
    r.M - r.T - r.T - (r.X - (r.T + r.T + -1) + (r.d + -r.n)) < -1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (-2 + 2 * r.T) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact704 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact705 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M - 2 * r.T - (r.Y - (-2 + 2 * r.T)) < -1 ∨ r.T - (r.M - r.T) < 2 *
      (1 - (r.X - (r.T + r.T + -1))) := by
  normalize_fact b0 4

private theorem fact706 {r : Register} (b0 : Outside false r (-1) true 2 4 1) :
    2 * r.T < r.Y - (-2 + (r.M - 2 * r.T + 1)) ∨ 0 < r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1 :=
      by
  normalize_fact b0 5

private theorem fact707 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact708 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact709 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact710 {r : Register} (b0 : Frame false r (-1) true 2) :
    0 < r.X - r.T + r.n ∨ r.X - r.T + r.n < 0 ∨ r.Y - (-2 + r.M + 1) + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y
      - (-2 + r.M + 1) + (-r.d - r.n) := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact711 {r : Register} (b0 : Outside false r (-1) true 2 4 2) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n < 0 ∨ 0 < r.n + r.d +
      (-2 + (r.M - 2 * r.T + 1) - r.Y) := by
  normalize_fact b0 5

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 g; have f8 := fact8 g; have f9 := fact9 z
  have f10 := fact10 s; have f11 := fact11 s; have f12 := fact12 s; have f13 := fact13 s
  have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p; have f17 := fact17 p
  have f18 := fact18 p; have f19 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact20 h; have f1 := fact21 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact22 g; have f5 := fact23 z; have f6 := fact12 s; have f7 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 g; have f8 := fact8 g
  have f9 := fact10 s; have f10 := fact11 s; have f11 := fact12 s; have f12 := fact13 s
  have f13 := fact24 p; have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p
  have f17 := fact17 p; have f18 := fact18 p; have f19 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact26 h; have f3 := fact21 h
  have f4 := fact5 h; have f5 := fact27 z; have f6 := fact19 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact3 h; have f3 := fact21 h
  have f4 := fact5 h; have f5 := fact28 g; have f6 := fact9 z; have f7 := fact29 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 1) : False := by
  have f0 := fact30 h; have f1 := fact25 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact26 h; have f5 := fact31 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact21 h; have f9 := fact5 h; have f10 := fact32 h; have f11 := fact33 h
  have f12 := fact34 h; have f13 := fact35 h; have f14 := fact36 g; have f15 := fact37 g
  have f16 := fact11 s; have f17 := fact13 s; have f18 := fact29 p; have f19 := fact18 p
  have f20 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact30 h; have f1 := fact25 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact31 h; have f5 := fact2 h; have f6 := fact21 h; have f7 := fact5 h
  have f8 := fact33 h; have f9 := fact34 h; have f10 := fact28 g; have f11 := fact36 g
  have f12 := fact37 g; have f13 := fact38 z; have f14 := fact11 s; have f15 := fact13 s
  have f16 := fact29 p; have f17 := fact18 p; have f18 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenLowFace7 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact26 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact21 h; have f7 := fact5 h
  have f8 := fact39 h; have f9 := fact40 h; have f10 := fact41 g; have f11 := fact42 g
  have f12 := fact43 g; have f13 := fact9 z; have f14 := fact44 z; have f15 := fact10 s
  have f16 := fact11 s; have f17 := fact12 s; have f18 := fact24 p; have f19 := fact14 p
  have f20 := fact17 p; have f21 := fact29 p; have f22 := fact18 p; have f23 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directEvenLowFace8 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact31 h; have f3 := fact2 h
  have f4 := fact21 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact39 h
  have f8 := fact42 g; have f9 := fact23 z; have f10 := fact11 s; have f11 := fact12 s
  have f12 := fact18 p; have f13 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace9 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact25 h; have f1 := fact0 h; have f2 := fact26 h; have f3 := fact31 h
  have f4 := fact21 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact45 h
  have f8 := fact39 h; have f9 := fact40 h; have f10 := fact41 g; have f11 := fact42 g
  have f12 := fact43 g; have f13 := fact38 z; have f14 := fact11 s; have f15 := fact12 s
  have f16 := fact24 p; have f17 := fact17 p; have f18 := fact18 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenLowFace10 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact31 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact35 h; have f7 := fact46 g
  have f8 := fact47 g; have f9 := fact9 z; have f10 := fact48 z; have f11 := fact10 s
  have f12 := fact11 s; have f13 := fact12 s; have f14 := fact13 s; have f15 := fact14 p
  have f16 := fact15 p; have f17 := fact16 p; have f18 := fact18 p; have f19 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenLowFace11 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact30 h; have f1 := fact20 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact26 h; have f5 := fact31 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact5 h; have f10 := fact33 h; have f11 := fact34 h
  have f12 := fact35 h; have f13 := fact49 h; have f14 := fact50 g; have f15 := fact51 z
  have f16 := fact10 s; have f17 := fact11 s; have f18 := fact12 s; have f19 := fact13 s
  have f20 := fact24 p; have f21 := fact29 p; have f22 := fact18 p; have f23 := fact19 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directEvenLowFace12 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact26 h; have f1 := fact4 h; have f2 := fact5 h; have f3 := fact50 g
  have f4 := fact52 z; have f5 := fact11 s; have f6 := fact24 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace13 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (z : Outside false r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact26 h; have f2 := fact5 h; have f3 := fact9 z
  have f4 := fact11 s; have f5 := fact53 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenLowFace14 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0) : False := by
  have f0 := fact26 h; have f1 := fact4 h; have f2 := fact5 h; have f3 := fact45 h
  have f4 := fact22 g; have f5 := fact11 s; have f6 := fact53 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace15 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact31 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact45 h
  have f8 := fact54 h; have f9 := fact33 h; have f10 := fact34 h; have f11 := fact55 h
  have f12 := fact36 g; have f13 := fact37 g; have f14 := fact56 z; have f15 := fact10 s
  have f16 := fact11 s; have f17 := fact12 s; have f18 := fact13 s; have f19 := fact57 p
  have f20 := fact58 p; have f21 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenLowFace16 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 1)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact31 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact45 h
  have f8 := fact33 h; have f9 := fact34 h; have f10 := fact36 g; have f11 := fact37 g
  have f12 := fact38 z; have f13 := fact10 s; have f14 := fact11 s; have f15 := fact12 s
  have f16 := fact13 s; have f17 := fact57 p; have f18 := fact58 p; have f19 := fact60 p
  have f20 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenLowFace17 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact31 h; have f1 := fact4 h; have f2 := fact45 h; have f3 := fact61 z
  have f4 := fact10 s; have f5 := fact11 s; have f6 := fact12 s; have f7 := fact13 s
  have f8 := fact57 p; have f9 := fact58 p; have f10 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenLowFace18 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact26 h; have f3 := fact31 h
  have f4 := fact2 h; have f5 := fact4 h; have f6 := fact5 h; have f7 := fact45 h
  have f8 := fact39 h; have f9 := fact42 g; have f10 := fact23 z; have f11 := fact11 s
  have f12 := fact12 s; have f13 := fact53 p; have f14 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenLowFace19 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact20 h; have f1 := fact0 h; have f2 := fact26 h; have f3 := fact31 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact5 h
  have f8 := fact39 h; have f9 := fact41 g; have f10 := fact42 g; have f11 := fact38 z
  have f12 := fact11 s; have f13 := fact12 s; have f14 := fact13 s; have f15 := fact53 p
  have f16 := fact60 p; have f17 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenLowFace20 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (g : Outside false r 1 false 0 3 2)
    (z : Outside false r 1 false 0 4 3) : False := by
  have f0 := fact25 h; have f1 := fact26 h; have f2 := fact21 h; have f3 := fact4 h
  have f4 := fact5 h; have f5 := fact41 g; have f6 := fact27 z; have f7 := fact13 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace21 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact26 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact5 h; have f6 := fact45 h; have f7 := fact33 h
  have f8 := fact34 h; have f9 := fact49 h; have f10 := fact46 g; have f11 := fact50 g
  have f12 := fact56 z; have f13 := fact51 z; have f14 := fact10 s; have f15 := fact11 s
  have f16 := fact12 s; have f17 := fact13 s; have f18 := fact57 p; have f19 := fact58 p
  have f20 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenLowFace22 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 3)
    (z : Outside false r 1 false 0 4 2) : False := by
  have f0 := fact26 h; have f1 := fact31 h; have f2 := fact4 h; have f3 := fact5 h
  have f4 := fact50 g; have f5 := fact52 z; have f6 := fact11 s; have f7 := fact53 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    Cover (fun i => (shape false r 1 i).contains r false 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace0 h s p g z
    · exact directEvenLowFace1 h s p g z
    · exact directEvenLowFace2 h s p g
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace4 h p g z
    · exact directEvenLowFace5 h s p g
    · exact directEvenLowFace6 h s p g z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace7 h s p g z
    · exact directEvenLowFace8 h s p g z
    · exact directEvenLowFace9 h s p g z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace10 h s p g z
    · exact directEvenLowFace11 h s p g z
    · exact directEvenLowFace12 h s p g z
    · exact directEvenLowFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace13 h s p z
    · exact directEvenLowFace14 h s p g
    · exact directEvenLowFace14 h s p g
    · exact directEvenLowFace14 h s p g
    · exact directEvenLowFace13 h s p z
    · exact directEvenLowFace15 h s p g z
    · exact directEvenLowFace16 h s p g z
    · exact directEvenLowFace17 h s p z
    · exact directEvenLowFace13 h s p z
    · exact directEvenLowFace18 h s p g z
    · exact directEvenLowFace19 h s p g z
    · exact directEvenLowFace20 h s g z
    · exact directEvenLowFace13 h s p z
    · exact directEvenLowFace21 h s p g z
    · exact directEvenLowFace22 h s p g z
    · exact directEvenLowFace17 h s p z

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 0)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact62 h; have f1 := fact63 h; have f2 := fact64 h; have f3 := fact65 h
  have f4 := fact66 h; have f5 := fact67 h; have f6 := fact68 h; have f7 := fact69 h
  have f8 := fact70 h; have f9 := fact71 h; have f10 := fact72 h; have f11 := fact73 g
  have f12 := fact74 g; have f13 := fact75 g; have f14 := fact76 z; have f15 := fact77 z
  have f16 := fact78 s; have f17 := fact79 s; have f18 := fact80 s; have f19 := fact81 p
  have f20 := fact82 p; have f21 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 0)
    (z : Outside false r 1 false 1 4 1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := g 0
  have bd8 := z 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 0)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact63 h; have f2 := fact64 h; have f3 := fact65 h
  have f4 := fact66 h; have f5 := fact67 h; have f6 := fact84 h; have f7 := fact68 h
  have f8 := fact69 h; have f9 := fact85 h; have f10 := fact86 h; have f11 := fact70 h
  have f12 := fact71 h; have f13 := fact72 h; have f14 := fact73 g; have f15 := fact74 g
  have f16 := fact75 g; have f17 := fact87 z; have f18 := fact78 s; have f19 := fact79 s
  have f20 := fact80 s; have f21 := fact88 s; have f22 := fact81 p; have f23 := fact82 p
  have f24 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact62 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact67 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact89 z; have f7 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact62 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact67 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact90 g; have f7 := fact76 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact67 h; have f5 := fact84 h; have f6 := fact68 h; have f7 := fact69 h
  have f8 := fact85 h; have f9 := fact86 h; have f10 := fact70 h; have f11 := fact91 h
  have f12 := fact92 h; have f13 := fact93 h; have f14 := fact94 g; have f15 := fact95 g
  have f16 := fact96 z; have f17 := fact79 s; have f18 := fact80 s; have f19 := fact88 s
  have f20 := fact97 p; have f21 := fact82 p; have f22 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact67 h; have f5 := fact68 h; have f6 := fact69 h; have f7 := fact85 h
  have f8 := fact86 h; have f9 := fact70 h; have f10 := fact91 h; have f11 := fact92 h
  have f12 := fact98 h; have f13 := fact94 g; have f14 := fact95 g; have f15 := fact99 z
  have f16 := fact78 s; have f17 := fact79 s; have f18 := fact80 s; have f19 := fact88 s
  have f20 := fact100 p; have f21 := fact82 p; have f22 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact67 h; have f5 := fact84 h; have f6 := fact68 h; have f7 := fact69 h
  have f8 := fact70 h; have f9 := fact101 h; have f10 := fact102 g; have f11 := fact103 g
  have f12 := fact76 z; have f13 := fact104 z; have f14 := fact79 s; have f15 := fact80 s
  have f16 := fact81 p; have f17 := fact82 p; have f18 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact62 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact67 h
  have f4 := fact84 h; have f5 := fact68 h; have f6 := fact69 h; have f7 := fact85 h
  have f8 := fact70 h; have f9 := fact102 g; have f10 := fact105 z; have f11 := fact79 s
  have f12 := fact80 s; have f13 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact67 h; have f5 := fact68 h; have f6 := fact69 h; have f7 := fact85 h
  have f8 := fact86 h; have f9 := fact70 h; have f10 := fact101 h; have f11 := fact102 g
  have f12 := fact103 g; have f13 := fact87 z; have f14 := fact78 s; have f15 := fact79 s
  have f16 := fact80 s; have f17 := fact81 p; have f18 := fact82 p; have f19 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact64 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact67 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact93 h; have f7 := fact106 g
  have f8 := fact76 z; have f9 := fact77 z; have f10 := fact88 s; have f11 := fact81 p
  have f12 := fact100 p; have f13 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact67 h; have f5 := fact84 h; have f6 := fact68 h; have f7 := fact69 h
  have f8 := fact85 h; have f9 := fact86 h; have f10 := fact107 h; have f11 := fact91 h
  have f12 := fact92 h; have f13 := fact93 h; have f14 := fact108 g; have f15 := fact96 z
  have f16 := fact79 s; have f17 := fact80 s; have f18 := fact88 s; have f19 := fact82 p
  have f20 := fact83 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact66 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact85 h; have f7 := fact108 g
  have f8 := fact87 z; have f9 := fact99 z; have f10 := fact79 s; have f11 := fact81 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact65 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact76 z; have f7 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace14 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 0) : False := by
  have f0 := fact62 h; have f1 := fact65 h; have f2 := fact66 h; have f3 := fact68 h
  have f4 := fact69 h; have f5 := fact85 h; have f6 := fact110 g; have f7 := fact109 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace15 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 0) : False := by
  have f0 := fact65 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact68 h; have f5 := fact69 h; have f6 := fact90 g; have f7 := fact76 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace16 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact69 h; have f5 := fact86 h; have f6 := fact70 h; have f7 := fact111 h
  have f8 := fact91 h; have f9 := fact92 h; have f10 := fact112 g; have f11 := fact94 g
  have f12 := fact113 z; have f13 := fact96 z; have f14 := fact79 s; have f15 := fact80 s
  have f16 := fact88 s; have f17 := fact114 p; have f18 := fact115 p; have f19 := fact116 p
  have f20 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenMiddleFace17 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 1)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact69 h; have f5 := fact85 h; have f6 := fact70 h; have f7 := fact91 h
  have f8 := fact92 h; have f9 := fact98 h; have f10 := fact112 g; have f11 := fact94 g
  have f12 := fact95 g; have f13 := fact87 z; have f14 := fact99 z; have f15 := fact79 s
  have f16 := fact80 s; have f17 := fact88 s; have f18 := fact114 p; have f19 := fact115 p
  have f20 := fact116 p; have f21 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenMiddleFace18 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (z : Outside false r 1 false 1 4 3) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact84 h; have f3 := fact69 h
  have f4 := fact118 z; have f5 := fact79 s; have f6 := fact80 s; have f7 := fact114 p
  have f8 := fact115 p; have f9 := fact116 p; have f10 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenMiddleFace19 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 2) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact69 h; have f5 := fact85 h; have f6 := fact70 h; have f7 := fact119 g
  have f8 := fact102 g; have f9 := fact79 s; have f10 := fact80 s; have f11 := fact114 p
  have f12 := fact115 p; have f13 := fact116 p; have f14 := fact120 p; have f15 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenMiddleFace20 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact69 h; have f5 := fact85 h; have f6 := fact70 h; have f7 := fact119 g
  have f8 := fact102 g; have f9 := fact87 z; have f10 := fact79 s; have f11 := fact80 s
  have f12 := fact114 p; have f13 := fact115 p; have f14 := fact116 p; have f15 := fact120 p
  have f16 := fact117 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenMiddleFace21 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (g : Outside false r 1 false 1 3 2)
    (z : Outside false r 1 false 1 4 3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := s 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace22 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 1) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact67 h; have f3 := fact84 h
  have f4 := fact69 h; have f5 := fact85 h; have f6 := fact107 h; have f7 := fact91 h
  have f8 := fact92 h; have f9 := fact108 g; have f10 := fact113 z; have f11 := fact96 z
  have f12 := fact79 s; have f13 := fact80 s; have f14 := fact88 s; have f15 := fact114 p
  have f16 := fact115 p; have f17 := fact116 p; have f18 := fact117 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace23 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (g : Outside false r 1 false 1 3 3)
    (z : Outside false r 1 false 1 4 2) : False := by
  have f0 := fact62 h; have f1 := fact66 h; have f2 := fact84 h; have f3 := fact69 h
  have f4 := fact85 h; have f5 := fact108 g; have f6 := fact99 z; have f7 := fact79 s
  have f8 := fact80 s; have f9 := fact114 p; have f10 := fact115 p; have f11 := fact116 p
  have f12 := fact117 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    Cover (fun i => (shape false r 1 i).contains r false 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace0 h s p g z
    · exact directEvenMiddleFace1 h g z
    · exact directEvenMiddleFace2 h s p g z
    · exact directEvenMiddleFace3 h p z
    · exact directEvenMiddleFace4 h g z
    · exact directEvenMiddleFace5 h s p g z
    · exact directEvenMiddleFace6 h s p g z
    · exact directEvenMiddleFace3 h p z
    · exact directEvenMiddleFace7 h s p g z
    · exact directEvenMiddleFace8 h s p g z
    · exact directEvenMiddleFace9 h s p g z
    · exact directEvenMiddleFace3 h p z
    · exact directEvenMiddleFace10 h s p g z
    · exact directEvenMiddleFace11 h s p g z
    · exact directEvenMiddleFace12 h s p g z
    · exact directEvenMiddleFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace15 h g z
    · exact directEvenMiddleFace16 h s p g z
    · exact directEvenMiddleFace17 h s p g z
    · exact directEvenMiddleFace18 h s p z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace19 h s p g
    · exact directEvenMiddleFace20 h s p g z
    · exact directEvenMiddleFace21 h s g z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace22 h s p g z
    · exact directEvenMiddleFace23 h s p g z
    · exact directEvenMiddleFace18 h s p z

private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 0)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact128 h
  have f8 := fact129 h; have f9 := fact130 h; have f10 := fact131 g; have f11 := fact132 g
  have f12 := fact133 g; have f13 := fact134 z; have f14 := fact135 z; have f15 := fact136 s
  have f16 := fact137 s; have f17 := fact138 s; have f18 := fact139 s; have f19 := fact140 p
  have f20 := fact141 p; have f21 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 0)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact122 h; have f1 := fact143 h; have f2 := fact126 h; have f3 := fact144 h
  have f4 := fact127 h; have f5 := fact145 g; have f6 := fact146 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 0)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact128 h
  have f8 := fact129 h; have f9 := fact130 h; have f10 := fact132 g; have f11 := fact133 g
  have f12 := fact147 z; have f13 := fact138 s; have f14 := fact139 s; have f15 := fact140 p
  have f16 := fact141 p; have f17 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact122 h; have f1 := fact143 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact144 h; have f5 := fact148 z; have f6 := fact142 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact122 h; have f1 := fact143 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact144 h; have f5 := fact149 g; have f6 := fact134 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact128 h
  have f8 := fact150 h; have f9 := fact151 h; have f10 := fact152 h; have f11 := fact153 h
  have f12 := fact154 g; have f13 := fact155 g; have f14 := fact156 z; have f15 := fact136 s
  have f16 := fact137 s; have f17 := fact138 s; have f18 := fact139 s; have f19 := fact157 p
  have f20 := fact158 p; have f21 := fact141 p; have f22 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact128 h
  have f8 := fact159 h; have f9 := fact150 h; have f10 := fact151 h; have f11 := fact152 h
  have f12 := fact160 h; have f13 := fact154 g; have f14 := fact155 g; have f15 := fact161 z
  have f16 := fact136 s; have f17 := fact137 s; have f18 := fact138 s; have f19 := fact139 s
  have f20 := fact158 p; have f21 := fact141 p; have f22 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 2)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact128 h; have f7 := fact150 h
  have f8 := fact162 h; have f9 := fact163 g; have f10 := fact164 g; have f11 := fact134 z
  have f12 := fact165 z; have f13 := fact136 s; have f14 := fact137 s; have f15 := fact138 s
  have f16 := fact157 p; have f17 := fact140 p; have f18 := fact141 p; have f19 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenHighFace8 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 2)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact143 h; have f3 := fact123 h
  have f4 := fact126 h; have f5 := fact144 h; have f6 := fact127 h; have f7 := fact150 h
  have f8 := fact163 g; have f9 := fact146 z; have f10 := fact137 s; have f11 := fact138 s
  have f12 := fact157 p; have f13 := fact141 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenHighFace9 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 2)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact125 h
  have f4 := fact126 h; have f5 := fact127 h; have f6 := fact150 h; have f7 := fact162 h
  have f8 := fact163 g; have f9 := fact164 g; have f10 := fact147 z; have f11 := fact137 s
  have f12 := fact138 s; have f13 := fact157 p; have f14 := fact140 p; have f15 := fact141 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenHighFace10 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact128 h; have f7 := fact153 h
  have f8 := fact166 g; have f9 := fact134 z; have f10 := fact135 z; have f11 := fact137 s
  have f12 := fact139 s; have f13 := fact140 p; have f14 := fact158 p; have f15 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenHighFace11 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact124 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact128 h
  have f8 := fact151 h; have f9 := fact152 h; have f10 := fact153 h; have f11 := fact167 g
  have f12 := fact156 z; have f13 := fact137 s; have f14 := fact138 s; have f15 := fact139 s
  have f16 := fact157 p; have f17 := fact158 p; have f18 := fact141 p; have f19 := fact142 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenHighFace12 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact122 h; have f1 := fact168 h; have f2 := fact143 h; have f3 := fact126 h
  have f4 := fact144 h; have f5 := fact127 h; have f6 := fact167 g; have f7 := fact147 z
  have f8 := fact137 s; have f9 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directEvenHighFace13 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0) : False := by
  have f0 := fact122 h; have f1 := fact126 h; have f2 := fact127 h; have f3 := fact145 g
  have f4 := fact137 s; have f5 := fact169 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenHighFace14 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (z : Outside false r 1 false 2 4 0) : False := by
  have f0 := fact122 h; have f1 := fact123 h; have f2 := fact126 h; have f3 := fact134 z
  have f4 := fact137 s; have f5 := fact169 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenHighFace15 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact150 h; have f5 := fact151 h; have f6 := fact152 h; have f7 := fact170 g
  have f8 := fact154 g; have f9 := fact171 z; have f10 := fact156 z; have f11 := fact137 s
  have f12 := fact138 s; have f13 := fact139 s; have f14 := fact169 p; have f15 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenHighFace16 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 1)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact143 h; have f3 := fact123 h
  have f4 := fact126 h; have f5 := fact144 h; have f6 := fact127 h; have f7 := fact150 h
  have f8 := fact151 h; have f9 := fact152 h; have f10 := fact160 h; have f11 := fact154 g
  have f12 := fact155 g; have f13 := fact147 z; have f14 := fact161 z; have f15 := fact137 s
  have f16 := fact138 s; have f17 := fact139 s; have f18 := fact169 p; have f19 := fact173 p
  have f20 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenHighFace17 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact122 h; have f1 := fact126 h; have f2 := fact174 z; have f3 := fact169 p
  have f4 := fact172 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenHighFace18 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact127 h; have f5 := fact150 h; have f6 := fact175 g; have f7 := fact163 g
  have f8 := fact137 s; have f9 := fact138 s; have f10 := fact169 p; have f11 := fact176 p
  have f12 := fact177 p; have f13 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenHighFace19 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 2) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact127 h; have f5 := fact150 h; have f6 := fact163 g; have f7 := fact137 s
  have f8 := fact138 s; have f9 := fact169 p; have f10 := fact178 p; have f11 := fact173 p
  have f12 := fact172 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHighFace20 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (g : Outside false r 1 false 2 3 2)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact122 h; have f1 := fact143 h; have f2 := fact126 h; have f3 := fact144 h
  have f4 := fact127 h; have f5 := fact175 g; have f6 := fact148 z; have f7 := fact139 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenHighFace21 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 1) : False := by
  have f0 := fact121 h; have f1 := fact122 h; have f2 := fact123 h; have f3 := fact126 h
  have f4 := fact127 h; have f5 := fact151 h; have f6 := fact152 h; have f7 := fact167 g
  have f8 := fact171 z; have f9 := fact156 z; have f10 := fact137 s; have f11 := fact138 s
  have f12 := fact169 p; have f13 := fact176 p; have f14 := fact172 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenHighFace22 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 3)
    (z : Outside false r 1 false 2 4 2) : False := by
  have f0 := fact122 h; have f1 := fact168 h; have f2 := fact143 h; have f3 := fact126 h
  have f4 := fact144 h; have f5 := fact127 h; have f6 := fact167 g; have f7 := fact147 z
  have f8 := fact137 s; have f9 := fact169 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directEvenHighFace23 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 2)
    (z : Outside false r 1 false 2 4 3) : False := by
  have f0 := fact121 h; have f1 := fact174 z; have f2 := fact137 s; have f3 := fact138 s
  have f4 := fact179 p; have f5 := fact176 p; have f6 := fact172 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    Cover (fun i => (shape false r 1 i).contains r false 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace0 h s p g z
    · exact directEvenHighFace1 h g z
    · exact directEvenHighFace2 h s p g z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace4 h g z
    · exact directEvenHighFace5 h s p g z
    · exact directEvenHighFace6 h s p g z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace7 h s p g z
    · exact directEvenHighFace8 h s p g z
    · exact directEvenHighFace9 h s p g z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace10 h s p g z
    · exact directEvenHighFace11 h s p g z
    · exact directEvenHighFace12 h s p g z
    · exact directEvenHighFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace13 h s p g
    · exact directEvenHighFace13 h s p g
    · exact directEvenHighFace13 h s p g
    · exact directEvenHighFace13 h s p g
    · exact directEvenHighFace14 h s p z
    · exact directEvenHighFace15 h s p g z
    · exact directEvenHighFace16 h s p g z
    · exact directEvenHighFace17 h p z
    · exact directEvenHighFace14 h s p z
    · exact directEvenHighFace18 h s p g
    · exact directEvenHighFace19 h s p g
    · exact directEvenHighFace20 h s g z
    · exact directEvenHighFace14 h s p z
    · exact directEvenHighFace21 h s p g z
    · exact directEvenHighFace22 h s p g z
    · exact directEvenHighFace23 h s p z

private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 0)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact180 h; have f1 := fact181 h; have f2 := fact182 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact185 h; have f6 := fact186 g; have f7 := fact187 g
  have f8 := fact188 z; have f9 := fact189 s; have f10 := fact190 s; have f11 := fact191 p
  have f12 := fact192 p; have f13 := fact193 p; have f14 := fact194 p; have f15 := fact195 p
  have f16 := fact196 p; have f17 := fact197 p; have f18 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 0)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact199 h; have f1 := fact181 h; have f2 := fact200 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact201 g; have f6 := fact202 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 0) : False := by
  have f0 := fact180 h; have f1 := fact181 h; have f2 := fact182 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact185 h; have f6 := fact186 g; have f7 := fact187 g
  have f8 := fact189 s; have f9 := fact190 s; have f10 := fact193 p; have f11 := fact194 p
  have f12 := fact195 p; have f13 := fact196 p; have f14 := fact197 p; have f15 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact199 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact200 h
  have f4 := fact184 h; have f5 := fact203 z; have f6 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact199 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact200 h
  have f4 := fact184 h; have f5 := fact204 g; have f6 := fact188 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 1) : False := by
  have f0 := fact199 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact182 h
  have f4 := fact200 h; have f5 := fact183 h; have f6 := fact184 h; have f7 := fact205 h
  have f8 := fact206 h; have f9 := fact207 h; have f10 := fact208 g; have f11 := fact209 g
  have f12 := fact210 s; have f13 := fact211 s; have f14 := fact196 p; have f15 := fact197 p
  have f16 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact180 h; have f1 := fact212 h; have f2 := fact181 h; have f3 := fact182 h
  have f4 := fact213 h; have f5 := fact214 h; have f6 := fact184 h; have f7 := fact205 h
  have f8 := fact206 h; have f9 := fact208 g; have f10 := fact209 g; have f11 := fact215 z
  have f12 := fact210 s; have f13 := fact211 s; have f14 := fact196 p; have f15 := fact197 p
  have f16 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact216 h; have f1 := fact217 h; have f2 := fact180 h; have f3 := fact181 h
  have f4 := fact182 h; have f5 := fact213 h; have f6 := fact183 h; have f7 := fact184 h
  have f8 := fact218 h; have f9 := fact219 g; have f10 := fact220 g; have f11 := fact188 z
  have f12 := fact221 z; have f13 := fact189 s; have f14 := fact190 s; have f15 := fact195 p
  have f16 := fact196 p; have f17 := fact197 p; have f18 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (g : Outside false r 1 true 0 3 2)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact199 h; have f1 := fact181 h; have f2 := fact200 h; have f3 := fact184 h
  have f4 := fact222 g; have f5 := fact202 z; have f6 := fact190 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace9 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2) : False := by
  have f0 := fact216 h; have f1 := fact181 h; have f2 := fact182 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact218 h; have f6 := fact219 g; have f7 := fact222 g
  have f8 := fact220 g; have f9 := fact189 s; have f10 := fact190 s; have f11 := fact195 p
  have f12 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace10 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact180 h; have f1 := fact212 h; have f2 := fact181 h; have f3 := fact213 h
  have f4 := fact184 h; have f5 := fact207 h; have f6 := fact223 g; have f7 := fact224 g
  have f8 := fact225 g; have f9 := fact188 z; have f10 := fact226 z; have f11 := fact211 s
  have f12 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace11 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact216 h; have f1 := fact199 h; have f2 := fact180 h; have f3 := fact181 h
  have f4 := fact182 h; have f5 := fact200 h; have f6 := fact183 h; have f7 := fact184 h
  have f8 := fact206 h; have f9 := fact207 h; have f10 := fact225 g; have f11 := fact227 z
  have f12 := fact210 s; have f13 := fact190 s; have f14 := fact211 s; have f15 := fact198 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddLowFace12 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact217 h; have f1 := fact199 h; have f2 := fact212 h; have f3 := fact213 h
  have f4 := fact214 h; have f5 := fact200 h; have f6 := fact184 h; have f7 := fact223 g
  have f8 := fact225 g; have f9 := fact228 z; have f10 := fact210 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLowFace13 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Outside false r 1 true 0 4 0) : False := by
  have f0 := fact199 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact200 h
  have f4 := fact184 h; have f5 := fact188 z; have f6 := fact229 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace14 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0) : False := by
  have f0 := fact199 h; have f1 := fact181 h; have f2 := fact200 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact201 g; have f6 := fact229 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace15 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact216 h; have f1 := fact199 h; have f2 := fact180 h; have f3 := fact181 h
  have f4 := fact182 h; have f5 := fact200 h; have f6 := fact183 h; have f7 := fact184 h
  have f8 := fact230 h; have f9 := fact205 h; have f10 := fact206 h; have f11 := fact231 h
  have f12 := fact208 g; have f13 := fact209 g; have f14 := fact202 z; have f15 := fact232 z
  have f16 := fact210 s; have f17 := fact190 s; have f18 := fact211 s; have f19 := fact229 p
  have f20 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directOddLowFace16 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact217 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact182 h
  have f4 := fact213 h; have f5 := fact184 h; have f6 := fact205 h; have f7 := fact206 h
  have f8 := fact208 g; have f9 := fact209 g; have f10 := fact228 z; have f11 := fact210 s
  have f12 := fact190 s; have f13 := fact211 s; have f14 := fact229 p; have f15 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddLowFace17 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact216 h; have f1 := fact199 h; have f2 := fact180 h; have f3 := fact181 h
  have f4 := fact182 h; have f5 := fact200 h; have f6 := fact184 h; have f7 := fact230 h
  have f8 := fact204 g; have f9 := fact234 z; have f10 := fact210 s; have f11 := fact190 s
  have f12 := fact233 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace18 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 2) : False := by
  have f0 := fact181 h; have f1 := fact182 h; have f2 := fact183 h; have f3 := fact184 h
  have f4 := fact219 g; have f5 := fact222 g; have f6 := fact210 s; have f7 := fact190 s
  have f8 := fact211 s; have f9 := fact235 p; have f10 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLowFace19 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (g : Outside false r 1 true 0 3 2)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact199 h; have f1 := fact181 h; have f2 := fact200 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact219 g; have f6 := fact203 z; have f7 := fact211 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddLowFace20 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 1) : False := by
  have f0 := fact216 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact182 h
  have f4 := fact214 h; have f5 := fact183 h; have f6 := fact184 h; have f7 := fact205 h
  have f8 := fact206 h; have f9 := fact236 h; have f10 := fact225 g; have f11 := fact232 z
  have f12 := fact227 z; have f13 := fact189 s; have f14 := fact210 s; have f15 := fact190 s
  have f16 := fact211 s; have f17 := fact229 p; have f18 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace21 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 2) : False := by
  have f0 := fact217 h; have f1 := fact199 h; have f2 := fact180 h; have f3 := fact182 h
  have f4 := fact214 h; have f5 := fact200 h; have f6 := fact184 h; have f7 := fact223 g
  have f8 := fact225 g; have f9 := fact228 z; have f10 := fact210 s; have f11 := fact235 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddLowFace22 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (z : Outside false r 1 true 0 4 3) : False := by
  have f0 := fact216 h; have f1 := fact180 h; have f2 := fact181 h; have f3 := fact182 h
  have f4 := fact183 h; have f5 := fact184 h; have f6 := fact230 h; have f7 := fact223 g
  have f8 := fact234 z; have f9 := fact210 s; have f10 := fact190 s; have f11 := fact211 s
  have f12 := fact237 p; have f13 := fact238 p; have f14 := fact239 p; have f15 := fact233 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    Cover (fun i => (shape false r 1 i).contains r true 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddLowFace0 h s p g z
    · exact directOddLowFace1 h g z
    · exact directOddLowFace2 h s p g
    · exact directOddLowFace3 h p z
    · exact directOddLowFace4 h g z
    · exact directOddLowFace5 h s p g
    · exact directOddLowFace6 h s p g z
    · exact directOddLowFace3 h p z
    · exact directOddLowFace7 h s p g z
    · exact directOddLowFace8 h s g z
    · exact directOddLowFace9 h s p g
    · exact directOddLowFace3 h p z
    · exact directOddLowFace10 h s p g z
    · exact directOddLowFace11 h s p g z
    · exact directOddLowFace12 h s g z
    · exact directOddLowFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddLowFace13 h p z
    · exact directOddLowFace1 h g z
    · exact directOddLowFace14 h p g
    · exact directOddLowFace14 h p g
    · exact directOddLowFace4 h g z
    · exact directOddLowFace15 h s p g z
    · exact directOddLowFace16 h s p g z
    · exact directOddLowFace17 h s p g z
    · exact directOddLowFace13 h p z
    · exact directOddLowFace18 h s p g
    · exact directOddLowFace18 h s p g
    · exact directOddLowFace19 h s g z
    · exact directOddLowFace13 h p z
    · exact directOddLowFace20 h s p g z
    · exact directOddLowFace21 h s p g z
    · exact directOddLowFace22 h s p g z

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 0)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact247 h
  have f8 := fact248 g; have f9 := fact249 g; have f10 := fact250 z; have f11 := fact251 s
  have f12 := fact252 s; have f13 := fact253 p; have f14 := fact254 p; have f15 := fact255 p
  have f16 := fact256 p; have f17 := fact257 p; have f18 := fact258 p; have f19 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 0)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact245 h
  have f4 := fact246 h; have f5 := fact261 h; have f6 := fact262 g; have f7 := fact263 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 0) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact247 h
  have f8 := fact248 g; have f9 := fact249 g; have f10 := fact251 s; have f11 := fact252 s
  have f12 := fact256 p; have f13 := fact257 p; have f14 := fact258 p; have f15 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact264 z; have f7 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact265 g; have f7 := fact250 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 1) : False := by
  have f0 := fact260 h; have f1 := fact240 h; have f2 := fact241 h; have f3 := fact242 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact245 h; have f7 := fact246 h
  have f8 := fact261 h; have f9 := fact266 h; have f10 := fact267 h; have f11 := fact268 h
  have f12 := fact269 g; have f13 := fact270 g; have f14 := fact271 s; have f15 := fact272 s
  have f16 := fact273 p; have f17 := fact258 p; have f18 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact266 h
  have f8 := fact267 h; have f9 := fact269 g; have f10 := fact270 g; have f11 := fact274 z
  have f12 := fact271 s; have f13 := fact272 s; have f14 := fact258 p; have f15 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace7 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 2)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact275 h
  have f8 := fact276 g; have f9 := fact277 g; have f10 := fact250 z; have f11 := fact278 z
  have f12 := fact251 s; have f13 := fact252 s; have f14 := fact253 p; have f15 := fact254 p
  have f16 := fact255 p; have f17 := fact256 p; have f18 := fact257 p; have f19 := fact273 p
  have f20 := fact258 p; have f21 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddMiddleFace8 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (g : Outside false r 1 true 1 3 2)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact245 h
  have f4 := fact246 h; have f5 := fact279 g; have f6 := fact263 z; have f7 := fact252 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace9 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 2) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact244 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact261 h; have f7 := fact275 h
  have f8 := fact276 g; have f9 := fact279 g; have f10 := fact277 g; have f11 := fact251 s
  have f12 := fact252 s; have f13 := fact257 p; have f14 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddMiddleFace10 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact268 h
  have f8 := fact280 g; have f9 := fact281 g; have f10 := fact282 z; have f11 := fact271 s
  have f12 := fact272 s; have f13 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddMiddleFace11 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact261 h; have f7 := fact283 h
  have f8 := fact267 h; have f9 := fact268 h; have f10 := fact281 g; have f11 := fact284 z
  have f12 := fact271 s; have f13 := fact252 s; have f14 := fact272 s; have f15 := fact259 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace12 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact281 g; have f7 := fact285 z
  have f8 := fact274 z; have f9 := fact271 s; have f10 := fact272 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddMiddleFace13 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact241 h; have f1 := fact242 h; have f2 := fact243 h; have f3 := fact244 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact250 z; have f7 := fact286 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace14 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 0) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact245 h
  have f4 := fact246 h; have f5 := fact261 h; have f6 := fact262 g; have f7 := fact286 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace15 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 0) : False := by
  have f0 := fact241 h; have f1 := fact242 h; have f2 := fact243 h; have f3 := fact244 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact265 g; have f7 := fact250 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace16 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact260 h; have f1 := fact240 h; have f2 := fact241 h; have f3 := fact242 h
  have f4 := fact243 h; have f5 := fact244 h; have f6 := fact245 h; have f7 := fact246 h
  have f8 := fact261 h; have f9 := fact287 h; have f10 := fact266 h; have f11 := fact267 h
  have f12 := fact288 h; have f13 := fact265 g; have f14 := fact269 g; have f15 := fact270 g
  have f16 := fact263 z; have f17 := fact289 z; have f18 := fact251 s; have f19 := fact271 s
  have f20 := fact272 s; have f21 := fact286 p; have f22 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directOddMiddleFace17 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact244 h; have f5 := fact245 h; have f6 := fact246 h; have f7 := fact266 h
  have f8 := fact267 h; have f9 := fact269 g; have f10 := fact270 g; have f11 := fact285 z
  have f12 := fact271 s; have f13 := fact272 s; have f14 := fact291 p; have f15 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace18 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 1)
    (z : Outside false r 1 true 1 4 3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := gap h 2 3 0 (-1)
  have bd8 := g 0
  have bd9 := z 5
  have bd10 := s 1 0
  have bd11 := s 2 0
  have bd12 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace19 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 2) : False := by
  have f0 := fact260 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact245 h
  have f4 := fact246 h; have f5 := fact261 h; have f6 := fact276 g; have f7 := fact279 g
  have f8 := fact271 s; have f9 := fact252 s; have f10 := fact272 s; have f11 := fact291 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddMiddleFace20 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 2)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact241 h; have f1 := fact243 h; have f2 := fact244 h; have f3 := fact245 h
  have f4 := fact279 g; have f5 := fact285 z; have f6 := fact271 s; have f7 := fact252 s
  have f8 := fact291 p; have f9 := fact290 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddMiddleFace21 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (g : Outside false r 1 true 1 3 2)
    (z : Outside false r 1 true 1 4 3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := s 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace22 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 1) : False := by
  have f0 := fact241 h; have f1 := fact242 h; have f2 := fact243 h; have f3 := fact244 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact261 h; have f7 := fact283 h
  have f8 := fact266 h; have f9 := fact267 h; have f10 := fact292 h; have f11 := fact281 g
  have f12 := fact289 z; have f13 := fact284 z; have f14 := fact251 s; have f15 := fact271 s
  have f16 := fact252 s; have f17 := fact272 s; have f18 := fact293 p; have f19 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace23 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 2) : False := by
  have f0 := fact241 h; have f1 := fact242 h; have f2 := fact243 h; have f3 := fact244 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact281 g; have f7 := fact285 z
  have f8 := fact274 z; have f9 := fact271 s; have f10 := fact291 p; have f11 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddMiddleFace24 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 3)
    (z : Outside false r 1 true 1 4 3) : False := by
  have f0 := fact240 h; have f1 := fact241 h; have f2 := fact242 h; have f3 := fact243 h
  have f4 := fact245 h; have f5 := fact246 h; have f6 := fact261 h; have f7 := fact283 h
  have f8 := fact287 h; have f9 := fact294 g; have f10 := fact295 z; have f11 := fact271 s
  have f12 := fact252 s; have f13 := fact272 s; have f14 := fact293 p; have f15 := fact290 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    Cover (fun i => (shape false r 1 i).contains r true 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace0 h s p g z
    · exact directOddMiddleFace1 h g z
    · exact directOddMiddleFace2 h s p g
    · exact directOddMiddleFace3 h p z
    · exact directOddMiddleFace4 h g z
    · exact directOddMiddleFace5 h s p g
    · exact directOddMiddleFace6 h s p g z
    · exact directOddMiddleFace3 h p z
    · exact directOddMiddleFace7 h s p g z
    · exact directOddMiddleFace8 h s g z
    · exact directOddMiddleFace9 h s p g
    · exact directOddMiddleFace3 h p z
    · exact directOddMiddleFace10 h s p g z
    · exact directOddMiddleFace11 h s p g z
    · exact directOddMiddleFace12 h s g z
    · exact directOddMiddleFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace1 h g z
    · exact directOddMiddleFace14 h p g
    · exact directOddMiddleFace14 h p g
    · exact directOddMiddleFace15 h g z
    · exact directOddMiddleFace16 h s p g z
    · exact directOddMiddleFace17 h s p g z
    · exact directOddMiddleFace18 h s p g z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace19 h s p g
    · exact directOddMiddleFace20 h s p g z
    · exact directOddMiddleFace21 h s g z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace22 h s p g z
    · exact directOddMiddleFace23 h s p g z
    · exact directOddMiddleFace24 h s p g z

private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact300 h; have f5 := fact301 g; have f6 := fact302 g; have f7 := fact303 s
  have f8 := fact304 s; have f9 := fact305 p; have f10 := fact306 p; have f11 := fact307 p
  have f12 := fact308 p; have f13 := fact309 p; have f14 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 0)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact298 h; have f3 := fact312 h
  have f4 := fact299 h; have f5 := fact313 g; have f6 := fact314 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact315 h; have f3 := fact298 h
  have f4 := fact312 h; have f5 := fact316 z; have f6 := fact310 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact315 h; have f3 := fact298 h
  have f4 := fact312 h; have f5 := fact317 g; have f6 := fact318 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact319 h; have f5 := fact298 h; have f6 := fact312 h; have f7 := fact320 h
  have f8 := fact321 h; have f9 := fact322 h; have f10 := fact323 g; have f11 := fact324 g
  have f12 := fact314 z; have f13 := fact325 s; have f14 := fact326 s; have f15 := fact309 p
  have f16 := fact310 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact315 h; have f3 := fact327 h
  have f4 := fact319 h; have f5 := fact298 h; have f6 := fact328 h; have f7 := fact320 h
  have f8 := fact321 h; have f9 := fact323 g; have f10 := fact324 g; have f11 := fact329 z
  have f12 := fact325 s; have f13 := fact326 s; have f14 := fact308 p; have f15 := fact309 p
  have f16 := fact310 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 2)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact330 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact327 h; have f5 := fact298 h; have f6 := fact312 h; have f7 := fact299 h
  have f8 := fact328 h; have f9 := fact331 h; have f10 := fact332 h; have f11 := fact333 h
  have f12 := fact334 g; have f13 := fact335 g; have f14 := fact336 g; have f15 := fact318 z
  have f16 := fact337 z; have f17 := fact304 s; have f18 := fact307 p; have f19 := fact309 p
  have f20 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 2)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact319 h; have f5 := fact298 h; have f6 := fact312 h; have f7 := fact299 h
  have f8 := fact332 h; have f9 := fact335 g; have f10 := fact314 z; have f11 := fact325 s
  have f12 := fact304 s; have f13 := fact309 p; have f14 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddHighFace8 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 2)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact296 h; have f1 := fact330 h; have f2 := fact297 h; have f3 := fact311 h
  have f4 := fact315 h; have f5 := fact319 h; have f6 := fact298 h; have f7 := fact312 h
  have f8 := fact299 h; have f9 := fact331 h; have f10 := fact332 h; have f11 := fact333 h
  have f12 := fact334 g; have f13 := fact335 g; have f14 := fact336 g; have f15 := fact338 z
  have f16 := fact303 s; have f17 := fact325 s; have f18 := fact304 s; have f19 := fact307 p
  have f20 := fact309 p; have f21 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddHighFace9 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact319 h; have f5 := fact298 h; have f6 := fact312 h; have f7 := fact299 h
  have f8 := fact322 h; have f9 := fact339 g; have f10 := fact318 z; have f11 := fact340 z
  have f12 := fact326 s; have f13 := fact305 p; have f14 := fact306 p; have f15 := fact308 p
  have f16 := fact309 p; have f17 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddHighFace10 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact296 h; have f1 := fact330 h; have f2 := fact297 h; have f3 := fact311 h
  have f4 := fact315 h; have f5 := fact319 h; have f6 := fact298 h; have f7 := fact312 h
  have f8 := fact299 h; have f9 := fact320 h; have f10 := fact321 h; have f11 := fact322 h
  have f12 := fact341 h; have f13 := fact342 g; have f14 := fact343 z; have f15 := fact303 s
  have f16 := fact325 s; have f17 := fact304 s; have f18 := fact326 s; have f19 := fact305 p
  have f20 := fact309 p; have f21 := fact310 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddHighFace11 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact344 h; have f3 := fact298 h
  have f4 := fact312 h; have f5 := fact299 h; have f6 := fact328 h; have f7 := fact342 g
  have f8 := fact338 z; have f9 := fact329 z; have f10 := fact325 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddHighFace12 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Outside false r 1 true 2 4 0) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact315 h; have f3 := fact298 h
  have f4 := fact312 h; have f5 := fact318 z; have f6 := fact345 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace13 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 0) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact298 h; have f3 := fact312 h
  have f4 := fact299 h; have f5 := fact313 g; have f6 := fact345 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace14 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact319 h; have f5 := fact298 h; have f6 := fact346 h; have f7 := fact312 h
  have f8 := fact299 h; have f9 := fact347 h; have f10 := fact320 h; have f11 := fact321 h
  have f12 := fact348 h; have f13 := fact317 g; have f14 := fact323 g; have f15 := fact324 g
  have f16 := fact314 z; have f17 := fact349 z; have f18 := fact303 s; have f19 := fact325 s
  have f20 := fact326 s; have f21 := fact350 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddHighFace15 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact315 h; have f3 := fact298 h
  have f4 := fact346 h; have f5 := fact312 h; have f6 := fact320 h; have f7 := fact321 h
  have f8 := fact323 g; have f9 := fact324 g; have f10 := fact338 z; have f11 := fact325 s
  have f12 := fact326 s; have f13 := fact351 p; have f14 := fact350 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddHighFace16 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 1)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact298 h; have f3 := fact312 h
  have f4 := fact317 g; have f5 := fact352 z; have f6 := fact350 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace17 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 2) : False := by
  have f0 := fact330 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact298 h; have f5 := fact312 h; have f6 := fact299 h; have f7 := fact331 h
  have f8 := fact332 h; have f9 := fact334 g; have f10 := fact335 g; have f11 := fact325 s
  have f12 := fact304 s; have f13 := fact326 s; have f14 := fact351 p; have f15 := fact350 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace18 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (g : Outside false r 1 true 2 3 2)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact297 h; have f1 := fact311 h; have f2 := fact298 h; have f3 := fact312 h
  have f4 := fact299 h; have f5 := fact334 g; have f6 := fact316 z; have f7 := fact326 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace19 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 1) : False := by
  have f0 := fact296 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact298 h; have f5 := fact346 h; have f6 := fact312 h; have f7 := fact299 h
  have f8 := fact320 h; have f9 := fact321 h; have f10 := fact341 h; have f11 := fact353 g
  have f12 := fact342 g; have f13 := fact349 z; have f14 := fact343 z; have f15 := fact303 s
  have f16 := fact325 s; have f17 := fact304 s; have f18 := fact354 p; have f19 := fact350 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddHighFace20 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Outside false r 1 true 2 3 3)
    (z : Outside false r 1 true 2 4 2) : False := by
  have f0 := fact330 h; have f1 := fact297 h; have f2 := fact311 h; have f3 := fact315 h
  have f4 := fact298 h; have f5 := fact312 h; have f6 := fact299 h; have f7 := fact342 g
  have f8 := fact338 z; have f9 := fact329 z; have f10 := fact325 s; have f11 := fact351 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddHighFace21 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (z : Outside false r 1 true 2 4 3) : False := by
  have f0 := fact297 h; have f1 := fact319 h; have f2 := fact298 h; have f3 := fact299 h
  have f4 := fact352 z; have f5 := fact325 s; have f6 := fact304 s; have f7 := fact345 p
  have f8 := fact354 p; have f9 := fact355 p; have f10 := fact350 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    Cover (fun i => (shape false r 1 i).contains r true 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace0 h s p g
    · exact directOddHighFace1 h g z
    · exact directOddHighFace0 h s p g
    · exact directOddHighFace2 h p z
    · exact directOddHighFace3 h g z
    · exact directOddHighFace4 h s p g z
    · exact directOddHighFace5 h s p g z
    · exact directOddHighFace2 h p z
    · exact directOddHighFace6 h s p g z
    · exact directOddHighFace7 h s p g z
    · exact directOddHighFace8 h s p g z
    · exact directOddHighFace2 h p z
    · exact directOddHighFace9 h s p g z
    · exact directOddHighFace10 h s p g z
    · exact directOddHighFace11 h s g z
    · exact directOddHighFace2 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace12 h p z
    · exact directOddHighFace1 h g z
    · exact directOddHighFace13 h p g
    · exact directOddHighFace13 h p g
    · exact directOddHighFace3 h g z
    · exact directOddHighFace14 h s p g z
    · exact directOddHighFace15 h s p g z
    · exact directOddHighFace16 h p g z
    · exact directOddHighFace12 h p z
    · exact directOddHighFace17 h s p g
    · exact directOddHighFace17 h s p g
    · exact directOddHighFace18 h s g z
    · exact directOddHighFace12 h p z
    · exact directOddHighFace19 h s p g z
    · exact directOddHighFace20 h s p g z
    · exact directOddHighFace21 h s p z

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact356 h; have f1 := fact357 h; have f2 := fact358 h; have f3 := fact359 h
  have f4 := fact360 h; have f5 := fact361 h; have f6 := fact362 h; have f7 := fact363 h
  have f8 := fact364 g; have f9 := fact365 g; have f10 := fact366 g; have f11 := fact367 z
  have f12 := fact368 z; have f13 := fact369 s; have f14 := fact370 s; have f15 := fact371 p
  have f16 := fact372 p; have f17 := fact373 p; have f18 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact356 h; have f1 := fact359 h; have f2 := fact360 h; have f3 := fact375 g
  have f4 := fact376 z; have f5 := fact370 s; have f6 := fact373 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact377 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact361 h; have f5 := fact380 z; have f6 := fact373 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0) : False := by
  have f0 := fact356 h; have f1 := fact377 h; have f2 := fact357 h; have f3 := fact358 h
  have f4 := fact381 h; have f5 := fact359 h; have f6 := fact382 h; have f7 := fact379 h
  have f8 := fact360 h; have f9 := fact361 h; have f10 := fact383 h; have f11 := fact384 h
  have f12 := fact362 h; have f13 := fact363 h; have f14 := fact364 g; have f15 := fact365 g
  have f16 := fact366 g; have f17 := fact369 s; have f18 := fact385 s; have f19 := fact386 s
  have f20 := fact370 s; have f21 := fact371 p; have f22 := fact373 p; have f23 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact377 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact361 h; have f5 := fact387 g; have f6 := fact388 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact389 h; have f1 := fact356 h; have f2 := fact377 h; have f3 := fact357 h
  have f4 := fact378 h; have f5 := fact381 h; have f6 := fact359 h; have f7 := fact382 h
  have f8 := fact379 h; have f9 := fact360 h; have f10 := fact361 h; have f11 := fact383 h
  have f12 := fact390 h; have f13 := fact391 h; have f14 := fact392 h; have f15 := fact393 g
  have f16 := fact394 g; have f17 := fact395 z; have f18 := fact385 s; have f19 := fact386 s
  have f20 := fact370 s; have f21 := fact373 p; have f22 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact389 h; have f1 := fact356 h; have f2 := fact377 h; have f3 := fact357 h
  have f4 := fact358 h; have f5 := fact378 h; have f6 := fact381 h; have f7 := fact359 h
  have f8 := fact382 h; have f9 := fact379 h; have f10 := fact360 h; have f11 := fact361 h
  have f12 := fact390 h; have f13 := fact396 h; have f14 := fact397 h; have f15 := fact392 h
  have f16 := fact393 g; have f17 := fact394 g; have f18 := fact398 z; have f19 := fact385 s
  have f20 := fact386 s; have f21 := fact370 s; have f22 := fact372 p; have f23 := fact373 p
  have f24 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 2) : False := by
  have f0 := fact378 h; have f1 := fact381 h; have f2 := fact361 h; have f3 := fact391 h
  have f4 := fact399 g; have f5 := fact400 g; have f6 := fact385 s; have f7 := fact386 s
  have f8 := fact373 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact389 h; have f1 := fact377 h; have f2 := fact357 h; have f3 := fact381 h
  have f4 := fact379 h; have f5 := fact360 h; have f6 := fact390 h; have f7 := fact391 h
  have f8 := fact400 g; have f9 := fact395 z; have f10 := fact385 s; have f11 := fact386 s
  have f12 := fact370 s; have f13 := fact373 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact377 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact381 h
  have f4 := fact379 h; have f5 := fact361 h; have f6 := fact400 g; have f7 := fact398 z
  have f8 := fact385 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 3)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact357 h; have f1 := fact358 h; have f2 := fact381 h; have f3 := fact359 h
  have f4 := fact361 h; have f5 := fact384 h; have f6 := fact401 g; have f7 := fact388 z
  have f8 := fact367 z; have f9 := fact369 s; have f10 := fact385 s; have f11 := fact370 s
  have f12 := fact371 p; have f13 := fact373 p; have f14 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (g : Outside false r (-1) false 0 3 3)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact356 h; have f1 := fact382 h; have f2 := fact379 h; have f3 := fact361 h
  have f4 := fact402 g; have f5 := fact376 z; have f6 := fact370 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 3) : False := by
  have f0 := fact358 h; have f1 := fact381 h; have f2 := fact359 h; have f3 := fact361 h
  have f4 := fact384 h; have f5 := fact402 g; have f6 := fact401 g; have f7 := fact369 s
  have f8 := fact370 s; have f9 := fact371 p; have f10 := fact373 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Outside false r (-1) false 0 4 0) : False := by
  have f0 := fact377 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact361 h; have f5 := fact388 z; have f6 := fact403 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 0)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact377 h; have f1 := fact378 h; have f2 := fact379 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact375 g; have f6 := fact376 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0) : False := by
  have f0 := fact377 h; have f1 := fact378 h; have f2 := fact379 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact375 g; have f6 := fact403 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact389 h; have f1 := fact357 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact390 h; have f5 := fact392 h; have f6 := fact404 g; have f7 := fact393 g
  have f8 := fact405 z; have f9 := fact395 z; have f10 := fact385 s; have f11 := fact386 s
  have f12 := fact370 s; have f13 := fact406 p; have f14 := fact407 p; have f15 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact389 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact381 h
  have f4 := fact361 h; have f5 := fact409 h; have f6 := fact387 g; have f7 := fact410 z
  have f8 := fact385 s; have f9 := fact386 s; have f10 := fact370 s; have f11 := fact403 p
  have f12 := fact406 p; have f13 := fact407 p; have f14 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace18 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 1)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact389 h; have f1 := fact357 h; have f2 := fact358 h; have f3 := fact378 h
  have f4 := fact381 h; have f5 := fact359 h; have f6 := fact382 h; have f7 := fact360 h
  have f8 := fact361 h; have f9 := fact390 h; have f10 := fact397 h; have f11 := fact392 h
  have f12 := fact404 g; have f13 := fact393 g; have f14 := fact394 g; have f15 := fact411 z
  have f16 := fact398 z; have f17 := fact385 s; have f18 := fact386 s; have f19 := fact370 s
  have f20 := fact403 p; have f21 := fact406 p; have f22 := fact407 p; have f23 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenLowFace19 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact389 h; have f1 := fact357 h; have f2 := fact358 h; have f3 := fact381 h
  have f4 := fact359 h; have f5 := fact361 h; have f6 := fact390 h; have f7 := fact392 h
  have f8 := fact400 g; have f9 := fact405 z; have f10 := fact395 z; have f11 := fact385 s
  have f12 := fact370 s; have f13 := fact406 p; have f14 := fact407 p; have f15 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenLowFace20 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact389 h; have f1 := fact357 h; have f2 := fact378 h; have f3 := fact381 h
  have f4 := fact361 h; have f5 := fact409 h; have f6 := fact412 g; have f7 := fact410 z
  have f8 := fact385 s; have f9 := fact370 s; have f10 := fact406 p; have f11 := fact407 p
  have f12 := fact408 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenLowFace21 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 2)
    (z : Outside false r (-1) false 0 4 3) : False := by
  have f0 := fact357 h; have f1 := fact378 h; have f2 := fact381 h; have f3 := fact361 h
  have f4 := fact400 g; have f5 := fact398 z; have f6 := fact385 s; have f7 := fact403 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace22 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 3)
    (z : Outside false r (-1) false 0 4 1) : False := by
  have f0 := fact389 h; have f1 := fact358 h; have f2 := fact378 h; have f3 := fact381 h
  have f4 := fact359 h; have f5 := fact361 h; have f6 := fact413 g; have f7 := fact402 g
  have f8 := fact376 z; have f9 := fact385 s; have f10 := fact370 s; have f11 := fact406 p
  have f12 := fact407 p; have f13 := fact414 p; have f14 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace23 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (g : Outside false r (-1) false 0 3 3)
    (z : Outside false r (-1) false 0 4 2) : False := by
  have f0 := fact377 h; have f1 := fact378 h; have f2 := fact379 h; have f3 := fact360 h
  have f4 := fact361 h; have f5 := fact413 g; have f6 := fact380 z; have f7 := fact386 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace24 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 3) : False := by
  have f0 := fact358 h; have f1 := fact381 h; have f2 := fact359 h; have f3 := fact361 h
  have f4 := fact413 g; have f5 := fact402 g; have f6 := fact370 s; have f7 := fact414 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    Cover (fun i => (shape false r (-1) i).contains r false 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenLowFace0 h s p g z
    · exact reverseEvenLowFace1 h s p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace3 h s p g
    · exact reverseEvenLowFace4 h g z
    · exact reverseEvenLowFace5 h s p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace6 h s p g z
    · exact reverseEvenLowFace7 h s p g
    · exact reverseEvenLowFace8 h s p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace9 h s g z
    · exact reverseEvenLowFace10 h s p g z
    · exact reverseEvenLowFace11 h s g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace12 h s p g
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenLowFace13 h p z
    · exact reverseEvenLowFace14 h g z
    · exact reverseEvenLowFace15 h p g
    · exact reverseEvenLowFace15 h p g
    · exact reverseEvenLowFace4 h g z
    · exact reverseEvenLowFace16 h s p g z
    · exact reverseEvenLowFace17 h s p g z
    · exact reverseEvenLowFace18 h s p g z
    · exact reverseEvenLowFace13 h p z
    · exact reverseEvenLowFace19 h s p g z
    · exact reverseEvenLowFace20 h s p g z
    · exact reverseEvenLowFace21 h s p g z
    · exact reverseEvenLowFace13 h p z
    · exact reverseEvenLowFace22 h s p g z
    · exact reverseEvenLowFace23 h s g z
    · exact reverseEvenLowFace24 h s p g

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 0)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact420 h; have f6 := fact421 h; have f7 := fact422 h
  have f8 := fact423 h; have f9 := fact424 h; have f10 := fact425 h; have f11 := fact426 h
  have f12 := fact427 g; have f13 := fact428 g; have f14 := fact429 z; have f15 := fact430 s
  have f16 := fact431 s; have f17 := fact432 s; have f18 := fact433 p; have f19 := fact434 p
  have f20 := fact435 p; have f21 := fact436 p; have f22 := fact437 p; have f23 := fact438 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 0)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact421 h
  have f4 := fact422 h; have f5 := fact439 h; have f6 := fact440 g; have f7 := fact441 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact442 z; have f7 := fact437 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact420 h; have f6 := fact421 h; have f7 := fact422 h
  have f8 := fact423 h; have f9 := fact424 h; have f10 := fact425 h; have f11 := fact426 h
  have f12 := fact427 g; have f13 := fact428 g; have f14 := fact430 s; have f15 := fact431 s
  have f16 := fact432 s; have f17 := fact435 p; have f18 := fact436 p; have f19 := fact437 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact443 g; have f7 := fact429 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 1) : False := by
  have f0 := fact416 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact420 h; have f5 := fact421 h; have f6 := fact422 h; have f7 := fact423 h
  have f8 := fact444 h; have f9 := fact445 h; have f10 := fact446 h; have f11 := fact447 g
  have f12 := fact448 g; have f13 := fact431 s; have f14 := fact449 s; have f15 := fact450 p
  have f16 := fact451 p; have f17 := fact437 p; have f18 := fact438 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact416 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact420 h; have f5 := fact421 h; have f6 := fact422 h; have f7 := fact444 h
  have f8 := fact446 h; have f9 := fact447 g; have f10 := fact448 g; have f11 := fact452 z
  have f12 := fact453 z; have f13 := fact431 s; have f14 := fact449 s; have f15 := fact451 p
  have f16 := fact438 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact421 h; have f6 := fact422 h; have f7 := fact445 h
  have f8 := fact454 g; have f9 := fact455 g; have f10 := fact456 z; have f11 := fact431 s
  have f12 := fact449 s; have f13 := fact437 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact421 h; have f6 := fact422 h; have f7 := fact439 h
  have f8 := fact423 h; have f9 := fact444 h; have f10 := fact445 h; have f11 := fact455 g
  have f12 := fact441 z; have f13 := fact457 z; have f14 := fact431 s; have f15 := fact449 s
  have f16 := fact432 s; have f17 := fact451 p; have f18 := fact437 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact455 g; have f7 := fact458 z
  have f8 := fact453 z; have f9 := fact431 s; have f10 := fact449 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 3)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact415 h; have f1 := fact416 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact420 h; have f6 := fact421 h; have f7 := fact422 h
  have f8 := fact423 h; have f9 := fact424 h; have f10 := fact459 g; have f11 := fact460 g
  have f12 := fact429 z; have f13 := fact461 z; have f14 := fact432 s; have f15 := fact433 p
  have f16 := fact434 p; have f17 := fact435 p; have f18 := fact436 p; have f19 := fact451 p
  have f20 := fact437 p; have f21 := fact438 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 3)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact439 h; have f7 := fact424 h
  have f8 := fact462 g; have f9 := fact460 g; have f10 := fact441 z; have f11 := fact463 z
  have f12 := fact430 s; have f13 := fact432 s; have f14 := fact438 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 3) : False := by
  have f0 := fact416 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact421 h
  have f4 := fact422 h; have f5 := fact439 h; have f6 := fact424 h; have f7 := fact459 g
  have f8 := fact462 g; have f9 := fact460 g; have f10 := fact432 s; have f11 := fact436 p
  have f12 := fact438 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenMiddleFace13 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact429 z; have f7 := fact464 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace14 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 0)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact420 h; have f3 := fact421 h
  have f4 := fact422 h; have f5 := fact439 h; have f6 := fact440 g; have f7 := fact441 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace15 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact421 h
  have f4 := fact422 h; have f5 := fact439 h; have f6 := fact440 g; have f7 := fact464 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace16 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 0) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact443 g; have f7 := fact429 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace17 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact415 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact422 h
  have f4 := fact439 h; have f5 := fact423 h; have f6 := fact444 h; have f7 := fact446 h
  have f8 := fact447 g; have f9 := fact448 g; have f10 := fact465 z; have f11 := fact431 s
  have f12 := fact449 s; have f13 := fact432 s; have f14 := fact466 p; have f15 := fact467 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenMiddleFace18 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact415 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact422 h
  have f4 := fact439 h; have f5 := fact423 h; have f6 := fact444 h; have f7 := fact468 h
  have f8 := fact469 h; have f9 := fact446 h; have f10 := fact470 z; have f11 := fact431 s
  have f12 := fact449 s; have f13 := fact432 s; have f14 := fact466 p; have f15 := fact467 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenMiddleFace19 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 1)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact415 h; have f1 := fact471 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact421 h; have f6 := fact422 h; have f7 := fact444 h
  have f8 := fact446 h; have f9 := fact447 g; have f10 := fact448 g; have f11 := fact452 z
  have f12 := fact431 s; have f13 := fact449 s; have f14 := fact464 p; have f15 := fact472 p
  have f16 := fact467 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace20 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 1) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact439 h; have f7 := fact423 h
  have f8 := fact444 h; have f9 := fact473 h; have f10 := fact446 h; have f11 := fact455 g
  have f12 := fact465 z; have f13 := fact457 z; have f14 := fact431 s; have f15 := fact449 s
  have f16 := fact432 s; have f17 := fact466 p; have f18 := fact474 p; have f19 := fact467 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenMiddleFace21 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact439 h; have f7 := fact423 h
  have f8 := fact469 h; have f9 := fact475 g; have f10 := fact470 z; have f11 := fact430 s
  have f12 := fact431 s; have f13 := fact449 s; have f14 := fact432 s; have f15 := fact466 p
  have f16 := fact467 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace22 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 2)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact455 g; have f7 := fact452 z
  have f8 := fact453 z; have f9 := fact431 s; have f10 := fact472 p; have f11 := fact467 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenMiddleFace23 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 3) : False := by
  have f0 := fact416 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact439 h; have f7 := fact459 g
  have f8 := fact462 g; have f9 := fact431 s; have f10 := fact432 s; have f11 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenMiddleFace24 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (g : Outside false r (-1) false 1 3 3)
    (z : Outside false r (-1) false 1 4 2) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := s 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseEvenMiddleFace25 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 3)
    (z : Outside false r (-1) false 1 4 3) : False := by
  have f0 := fact415 h; have f1 := fact417 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 h; have f6 := fact462 g; have f7 := fact452 z
  have f8 := fact431 s; have f9 := fact432 s; have f10 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    Cover (fun i => (shape false r (-1) i).contains r false 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenMiddleFace0 h s p g z
    · exact reverseEvenMiddleFace1 h g z
    · exact reverseEvenMiddleFace2 h p z
    · exact reverseEvenMiddleFace3 h s p g
    · exact reverseEvenMiddleFace4 h g z
    · exact reverseEvenMiddleFace5 h s p g
    · exact reverseEvenMiddleFace2 h p z
    · exact reverseEvenMiddleFace6 h s p g z
    · exact reverseEvenMiddleFace7 h s p g z
    · exact reverseEvenMiddleFace8 h s p g z
    · exact reverseEvenMiddleFace2 h p z
    · exact reverseEvenMiddleFace9 h s g z
    · exact reverseEvenMiddleFace10 h s p g z
    · exact reverseEvenMiddleFace11 h s p g z
    · exact reverseEvenMiddleFace2 h p z
    · exact reverseEvenMiddleFace12 h s p g
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenMiddleFace13 h p z
    · exact reverseEvenMiddleFace14 h g z
    · exact reverseEvenMiddleFace15 h p g
    · exact reverseEvenMiddleFace15 h p g
    · exact reverseEvenMiddleFace16 h g z
    · exact reverseEvenMiddleFace17 h s p g z
    · exact reverseEvenMiddleFace18 h s p z
    · exact reverseEvenMiddleFace19 h s p g z
    · exact reverseEvenMiddleFace13 h p z
    · exact reverseEvenMiddleFace20 h s p g z
    · exact reverseEvenMiddleFace21 h s p g z
    · exact reverseEvenMiddleFace22 h s p g z
    · exact reverseEvenMiddleFace13 h p z
    · exact reverseEvenMiddleFace23 h s p g
    · exact reverseEvenMiddleFace24 h s g z
    · exact reverseEvenMiddleFace25 h s p g z

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 0) : False := by
  have f0 := fact476 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact480 h; have f5 := fact481 h; have f6 := fact482 g; have f7 := fact483 g
  have f8 := fact484 s; have f9 := fact485 s; have f10 := fact486 s; have f11 := fact487 p
  have f12 := fact488 p; have f13 := fact489 p; have f14 := fact490 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 0)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact478 h; have f3 := fact492 h
  have f4 := fact479 h; have f5 := fact493 g; have f6 := fact494 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact495 h; have f3 := fact478 h
  have f4 := fact492 h; have f5 := fact496 z; have f6 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact495 h; have f3 := fact478 h
  have f4 := fact492 h; have f5 := fact497 g; have f6 := fact498 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 1) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact491 h; have f3 := fact495 h
  have f4 := fact477 h; have f5 := fact500 h; have f6 := fact478 h; have f7 := fact501 h
  have f8 := fact492 h; have f9 := fact480 h; have f10 := fact502 h; have f11 := fact503 h
  have f12 := fact504 h; have f13 := fact505 h; have f14 := fact506 g; have f15 := fact507 g
  have f16 := fact508 s; have f17 := fact485 s; have f18 := fact509 p; have f19 := fact510 p
  have f20 := fact489 p; have f21 := fact490 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact495 h; have f3 := fact477 h
  have f4 := fact500 h; have f5 := fact478 h; have f6 := fact480 h; have f7 := fact503 h
  have f8 := fact505 h; have f9 := fact506 g; have f10 := fact507 g; have f11 := fact511 z
  have f12 := fact512 z; have f13 := fact508 s; have f14 := fact510 p; have f15 := fact489 p
  have f16 := fact490 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact476 h; have f1 := fact495 h; have f2 := fact477 h; have f3 := fact478 h
  have f4 := fact480 h; have f5 := fact504 h; have f6 := fact513 g; have f7 := fact514 g
  have f8 := fact498 z; have f9 := fact515 z; have f10 := fact508 s; have f11 := fact485 s
  have f12 := fact510 p; have f13 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact491 h; have f3 := fact495 h
  have f4 := fact500 h; have f5 := fact478 h; have f6 := fact492 h; have f7 := fact479 h
  have f8 := fact503 h; have f9 := fact504 h; have f10 := fact514 g; have f11 := fact494 z
  have f12 := fact516 z; have f13 := fact508 s; have f14 := fact485 s; have f15 := fact486 s
  have f16 := fact510 p; have f17 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact478 h; have f3 := fact492 h
  have f4 := fact514 g; have f5 := fact511 z; have f6 := fact508 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 3)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact491 h; have f3 := fact495 h
  have f4 := fact478 h; have f5 := fact492 h; have f6 := fact479 h; have f7 := fact517 h
  have f8 := fact518 g; have f9 := fact519 g; have f10 := fact498 z; have f11 := fact520 z
  have f12 := fact484 s; have f13 := fact486 s; have f14 := fact509 p; have f15 := fact521 p
  have f16 := fact487 p; have f17 := fact488 p; have f18 := fact510 p; have f19 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 3)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact478 h; have f3 := fact492 h
  have f4 := fact522 g; have f5 := fact494 z; have f6 := fact486 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 3) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact491 h; have f3 := fact478 h
  have f4 := fact492 h; have f5 := fact479 h; have f6 := fact517 h; have f7 := fact518 g
  have f8 := fact522 g; have f9 := fact519 g; have f10 := fact484 s; have f11 := fact486 s
  have f12 := fact488 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Outside false r (-1) false 2 4 0) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact495 h; have f3 := fact478 h
  have f4 := fact492 h; have f5 := fact498 z; have f6 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact478 h; have f3 := fact492 h
  have f4 := fact479 h; have f5 := fact493 g; have f6 := fact523 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact495 h; have f3 := fact500 h
  have f4 := fact478 h; have f5 := fact503 h; have f6 := fact505 h; have f7 := fact506 g
  have f8 := fact507 g; have f9 := fact524 z; have f10 := fact508 s; have f11 := fact485 s
  have f12 := fact523 p; have f13 := fact525 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact476 h; have f1 := fact495 h; have f2 := fact478 h; have f3 := fact526 h
  have f4 := fact527 z; have f5 := fact508 s; have f6 := fact486 s; have f7 := fact523 p
  have f8 := fact525 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 1)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact491 h; have f3 := fact495 h
  have f4 := fact477 h; have f5 := fact478 h; have f6 := fact492 h; have f7 := fact480 h
  have f8 := fact503 h; have f9 := fact505 h; have f10 := fact506 g; have f11 := fact507 g
  have f12 := fact511 z; have f13 := fact508 s; have f14 := fact485 s; have f15 := fact528 p
  have f16 := fact525 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace17 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 1) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact495 h; have f3 := fact500 h
  have f4 := fact478 h; have f5 := fact479 h; have f6 := fact503 h; have f7 := fact529 h
  have f8 := fact505 h; have f9 := fact514 g; have f10 := fact524 z; have f11 := fact516 z
  have f12 := fact508 s; have f13 := fact486 s; have f14 := fact523 p; have f15 := fact530 p
  have f16 := fact525 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace18 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact476 h; have f1 := fact495 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact526 h; have f5 := fact531 g; have f6 := fact527 z; have f7 := fact508 s
  have f8 := fact486 s; have f9 := fact523 p; have f10 := fact532 p; have f11 := fact533 p
  have f12 := fact530 p; have f13 := fact525 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenHighFace19 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (g : Outside false r (-1) false 2 3 3)
    (z : Outside false r (-1) false 2 4 2) : False := by
  have f0 := fact476 h; have f1 := fact491 h; have f2 := fact478 h; have f3 := fact492 h
  have f4 := fact479 h; have f5 := fact518 g; have f6 := fact496 z; have f7 := fact485 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHighFace20 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 3)
    (z : Outside false r (-1) false 2 4 3) : False := by
  have f0 := fact499 h; have f1 := fact476 h; have f2 := fact495 h; have f3 := fact478 h
  have f4 := fact479 h; have f5 := fact518 g; have f6 := fact522 g; have f7 := fact511 z
  have f8 := fact508 s; have f9 := fact486 s; have f10 := fact534 p; have f11 := fact533 p
  have f12 := fact528 p; have f13 := fact530 p; have f14 := fact525 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    Cover (fun i => (shape false r (-1) i).contains r false 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace0 h s p g
    · exact reverseEvenHighFace1 h g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace0 h s p g
    · exact reverseEvenHighFace3 h g z
    · exact reverseEvenHighFace4 h s p g
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace5 h s p g z
    · exact reverseEvenHighFace6 h s p g z
    · exact reverseEvenHighFace7 h s p g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace8 h s g z
    · exact reverseEvenHighFace9 h s p g z
    · exact reverseEvenHighFace10 h s g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace11 h s p g
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace12 h p z
    · exact reverseEvenHighFace1 h g z
    · exact reverseEvenHighFace13 h p g
    · exact reverseEvenHighFace13 h p g
    · exact reverseEvenHighFace3 h g z
    · exact reverseEvenHighFace14 h s p g z
    · exact reverseEvenHighFace15 h s p z
    · exact reverseEvenHighFace16 h s p g z
    · exact reverseEvenHighFace12 h p z
    · exact reverseEvenHighFace17 h s p g z
    · exact reverseEvenHighFace18 h s p g z
    · exact reverseEvenHighFace8 h s g z
    · exact reverseEvenHighFace12 h p z
    · exact reverseEvenHighFace10 h s g z
    · exact reverseEvenHighFace19 h s g z
    · exact reverseEvenHighFace20 h s p g z

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact535 h; have f1 := fact536 h; have f2 := fact537 h; have f3 := fact538 h
  have f4 := fact539 h; have f5 := fact540 h; have f6 := fact541 h; have f7 := fact542 g
  have f8 := fact543 g; have f9 := fact544 g; have f10 := fact545 z; have f11 := fact546 z
  have f12 := fact547 s; have f13 := fact548 s; have f14 := fact549 p; have f15 := fact550 p
  have f16 := fact551 p; have f17 := fact552 p; have f18 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact554 h; have f1 := fact536 h; have f2 := fact555 h; have f3 := fact556 h
  have f4 := fact538 h; have f5 := fact557 g; have f6 := fact558 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact554 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact555 h
  have f4 := fact538 h; have f5 := fact559 z; have f6 := fact552 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 0)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact535 h; have f1 := fact560 h; have f2 := fact536 h; have f3 := fact561 h
  have f4 := fact562 h; have f5 := fact556 h; have f6 := fact538 h; have f7 := fact563 h
  have f8 := fact540 h; have f9 := fact541 h; have f10 := fact564 h; have f11 := fact557 g
  have f12 := fact542 g; have f13 := fact543 g; have f14 := fact544 g; have f15 := fact565 z
  have f16 := fact547 s; have f17 := fact548 s; have f18 := fact551 p; have f19 := fact552 p
  have f20 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact554 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact555 h
  have f4 := fact538 h; have f5 := fact566 g; have f6 := fact545 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact567 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact562 h; have f5 := fact556 h; have f6 := fact538 h; have f7 := fact568 h
  have f8 := fact569 h; have f9 := fact570 h; have f10 := fact571 g; have f11 := fact572 g
  have f12 := fact573 z; have f13 := fact574 s; have f14 := fact575 s; have f15 := fact548 s
  have f16 := fact576 p; have f17 := fact552 p; have f18 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact567 h; have f1 := fact577 h; have f2 := fact535 h; have f3 := fact537 h
  have f4 := fact562 h; have f5 := fact555 h; have f6 := fact556 h; have f7 := fact538 h
  have f8 := fact568 h; have f9 := fact578 h; have f10 := fact570 h; have f11 := fact571 g
  have f12 := fact572 g; have f13 := fact565 z; have f14 := fact579 z; have f15 := fact574 s
  have f16 := fact575 s; have f17 := fact548 s; have f18 := fact576 p; have f19 := fact552 p
  have f20 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact567 h; have f1 := fact554 h; have f2 := fact535 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact555 h; have f6 := fact538 h; have f7 := fact569 h
  have f8 := fact580 g; have f9 := fact545 z; have f10 := fact546 z; have f11 := fact574 s
  have f12 := fact575 s; have f13 := fact551 p; have f14 := fact552 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact567 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact556 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact568 h
  have f8 := fact570 h; have f9 := fact581 g; have f10 := fact573 z; have f11 := fact574 s
  have f12 := fact548 s; have f13 := fact549 p; have f14 := fact576 p; have f15 := fact552 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact577 h; have f1 := fact554 h; have f2 := fact560 h; have f3 := fact536 h
  have f4 := fact561 h; have f5 := fact562 h; have f6 := fact555 h; have f7 := fact556 h
  have f8 := fact538 h; have f9 := fact582 g; have f10 := fact580 g; have f11 := fact581 g
  have f12 := fact565 z; have f13 := fact579 z; have f14 := fact574 s; have f15 := fact548 s
  have f16 := fact552 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace10 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact577 h; have f1 := fact535 h; have f2 := fact560 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact561 h; have f6 := fact562 h; have f7 := fact555 h
  have f8 := fact538 h; have f9 := fact583 h; have f10 := fact563 h; have f11 := fact564 h
  have f12 := fact584 g; have f13 := fact585 g; have f14 := fact545 z; have f15 := fact586 z
  have f16 := fact548 s; have f17 := fact549 p; have f18 := fact551 p; have f19 := fact552 p
  have f20 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddLowFace11 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact567 h; have f1 := fact554 h; have f2 := fact535 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact562 h; have f6 := fact555 h; have f7 := fact556 h
  have f8 := fact538 h; have f9 := fact568 h; have f10 := fact563 h; have f11 := fact584 g
  have f12 := fact558 z; have f13 := fact547 s; have f14 := fact574 s; have f15 := fact548 s
  have f16 := fact552 p; have f17 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddLowFace12 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact567 h; have f1 := fact535 h; have f2 := fact560 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact561 h; have f6 := fact556 h; have f7 := fact538 h
  have f8 := fact563 h; have f9 := fact564 h; have f10 := fact584 g; have f11 := fact585 g
  have f12 := fact565 z; have f13 := fact574 s; have f14 := fact548 s; have f15 := fact549 p
  have f16 := fact551 p; have f17 := fact552 p; have f18 := fact553 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddLowFace13 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Outside false r (-1) true 0 4 0) : False := by
  have f0 := fact554 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact555 h
  have f4 := fact538 h; have f5 := fact545 z; have f6 := fact587 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace14 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0) : False := by
  have f0 := fact554 h; have f1 := fact536 h; have f2 := fact555 h; have f3 := fact556 h
  have f4 := fact538 h; have f5 := fact557 g; have f6 := fact587 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace15 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact535 h; have f1 := fact536 h; have f2 := fact537 h; have f3 := fact538 h
  have f4 := fact568 h; have f5 := fact570 h; have f6 := fact588 g; have f7 := fact571 g
  have f8 := fact589 z; have f9 := fact573 z; have f10 := fact574 s; have f11 := fact575 s
  have f12 := fact548 s; have f13 := fact590 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddLowFace16 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact537 h; have f1 := fact591 z; have f2 := fact574 s; have f3 := fact592 p
  have f4 := fact590 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem reverseOddLowFace17 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 1)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact577 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact562 h; have f5 := fact555 h; have f6 := fact556 h; have f7 := fact538 h
  have f8 := fact568 h; have f9 := fact578 h; have f10 := fact570 h; have f11 := fact571 g
  have f12 := fact572 g; have f13 := fact565 z; have f14 := fact579 z; have f15 := fact547 s
  have f16 := fact574 s; have f17 := fact575 s; have f18 := fact548 s; have f19 := fact592 p
  have f20 := fact593 p; have f21 := fact590 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddLowFace18 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact567 h; have f1 := fact554 h; have f2 := fact535 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact555 h; have f6 := fact556 h; have f7 := fact538 h
  have f8 := fact568 h; have f9 := fact570 h; have f10 := fact581 g; have f11 := fact589 z
  have f12 := fact573 z; have f13 := fact574 s; have f14 := fact548 s; have f15 := fact590 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddLowFace19 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 2)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact554 h; have f1 := fact560 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact561 h; have f5 := fact555 h; have f6 := fact556 h; have f7 := fact538 h
  have f8 := fact582 g; have f9 := fact581 g; have f10 := fact565 z; have f11 := fact579 z
  have f12 := fact574 s; have f13 := fact592 p; have f14 := fact590 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddLowFace20 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 1) : False := by
  have f0 := fact567 h; have f1 := fact577 h; have f2 := fact554 h; have f3 := fact535 h
  have f4 := fact536 h; have f5 := fact537 h; have f6 := fact555 h; have f7 := fact556 h
  have f8 := fact538 h; have f9 := fact583 h; have f10 := fact568 h; have f11 := fact563 h
  have f12 := fact584 g; have f13 := fact558 z; have f14 := fact547 s; have f15 := fact574 s
  have f16 := fact548 s; have f17 := fact587 p; have f18 := fact593 p; have f19 := fact590 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddLowFace21 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 2) : False := by
  have f0 := fact554 h; have f1 := fact536 h; have f2 := fact555 h; have f3 := fact556 h
  have f4 := fact538 h; have f5 := fact594 g; have f6 := fact559 z; have f7 := fact575 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace22 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 3)
    (z : Outside false r (-1) true 0 4 3) : False := by
  have f0 := fact567 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact556 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact563 h
  have f8 := fact594 g; have f9 := fact584 g; have f10 := fact565 z; have f11 := fact574 s
  have f12 := fact548 s; have f13 := fact587 p; have f14 := fact595 p; have f15 := fact592 p
  have f16 := fact590 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    Cover (fun i => (shape false r (-1) i).contains r true 0) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace0 h s p g z
    · exact reverseOddLowFace1 h g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace3 h s p g z
    · exact reverseOddLowFace4 h g z
    · exact reverseOddLowFace5 h s p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace6 h s p g z
    · exact reverseOddLowFace7 h s p g z
    · exact reverseOddLowFace8 h s p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace9 h s p g z
    · exact reverseOddLowFace10 h s p g z
    · exact reverseOddLowFace11 h s p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace1 h g z
    · exact reverseOddLowFace14 h p g
    · exact reverseOddLowFace14 h p g
    · exact reverseOddLowFace4 h g z
    · exact reverseOddLowFace15 h s p g z
    · exact reverseOddLowFace16 h s p z
    · exact reverseOddLowFace17 h s p g z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace18 h s p g z
    · exact reverseOddLowFace16 h s p z
    · exact reverseOddLowFace19 h s p g z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace20 h s p g z
    · exact reverseOddLowFace21 h s g z
    · exact reverseOddLowFace22 h s p g z

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 0)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact596 h; have f1 := fact597 h; have f2 := fact598 h; have f3 := fact599 h
  have f4 := fact600 h; have f5 := fact601 h; have f6 := fact602 h; have f7 := fact603 h
  have f8 := fact604 h; have f9 := fact605 h; have f10 := fact606 g; have f11 := fact607 g
  have f12 := fact608 g; have f13 := fact609 z; have f14 := fact610 z; have f15 := fact611 z
  have f16 := fact612 s; have f17 := fact613 s; have f18 := fact614 p; have f19 := fact615 p
  have f20 := fact616 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 0)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact617 h; have f6 := fact618 g; have f7 := fact619 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact620 z; have f7 := fact615 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 0)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact621 h; have f9 := fact604 h; have f10 := fact605 h; have f11 := fact606 g
  have f12 := fact607 g; have f13 := fact608 g; have f14 := fact622 z; have f15 := fact612 s
  have f16 := fact623 s; have f17 := fact624 s; have f18 := fact613 s; have f19 := fact614 p
  have f20 := fact615 p; have f21 := fact616 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact625 g; have f7 := fact609 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact596 h; have f1 := fact597 h; have f2 := fact598 h; have f3 := fact599 h
  have f4 := fact600 h; have f5 := fact601 h; have f6 := fact602 h; have f7 := fact603 h
  have f8 := fact626 h; have f9 := fact627 h; have f10 := fact628 h; have f11 := fact629 g
  have f12 := fact630 z; have f13 := fact623 s; have f14 := fact624 s; have f15 := fact613 s
  have f16 := fact631 p; have f17 := fact615 p; have f18 := fact616 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact626 h; have f9 := fact632 h; have f10 := fact628 h; have f11 := fact629 g
  have f12 := fact633 g; have f13 := fact634 z; have f14 := fact623 s; have f15 := fact624 s
  have f16 := fact613 s; have f17 := fact635 p; have f18 := fact615 p; have f19 := fact616 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact596 h; have f1 := fact597 h; have f2 := fact598 h; have f3 := fact599 h
  have f4 := fact600 h; have f5 := fact601 h; have f6 := fact602 h; have f7 := fact603 h
  have f8 := fact627 h; have f9 := fact636 g; have f10 := fact609 z; have f11 := fact611 z
  have f12 := fact624 s; have f13 := fact614 p; have f14 := fact635 p; have f15 := fact615 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact626 h; have f9 := fact628 h; have f10 := fact637 g; have f11 := fact630 z
  have f12 := fact623 s; have f13 := fact624 s; have f14 := fact613 s; have f15 := fact615 p
  have f16 := fact616 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact601 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact617 h; have f7 := fact637 g
  have f8 := fact634 z; have f9 := fact623 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 3)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact621 h
  have f8 := fact638 h; have f9 := fact639 g; have f10 := fact640 g; have f11 := fact609 z
  have f12 := fact641 z; have f13 := fact613 s; have f14 := fact614 p; have f15 := fact615 p
  have f16 := fact616 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 3)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact626 h; have f9 := fact621 h; have f10 := fact639 g; have f11 := fact619 z
  have f12 := fact623 s; have f13 := fact613 s; have f14 := fact631 p; have f15 := fact615 p
  have f16 := fact616 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (g : Outside false r (-1) true 1 3 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact642 h; have f9 := fact621 h; have f10 := fact638 h; have f11 := fact639 g
  have f12 := fact640 g; have f13 := fact612 s; have f14 := fact623 s; have f15 := fact624 s
  have f16 := fact613 s; have f17 := fact614 p; have f18 := fact615 p; have f19 := fact616 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact598 h; have f1 := fact599 h; have f2 := fact600 h; have f3 := fact601 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact609 z; have f7 := fact643 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 0)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact598 h; have f1 := fact599 h; have f2 := fact601 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact617 h; have f6 := fact618 g; have f7 := fact619 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace15 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact617 h; have f6 := fact618 g; have f7 := fact643 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace16 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 0) : False := by
  have f0 := fact598 h; have f1 := fact599 h; have f2 := fact600 h; have f3 := fact601 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact625 g; have f7 := fact609 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace17 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact626 h
  have f8 := fact628 h; have f9 := fact644 g; have f10 := fact629 g; have f11 := fact645 z
  have f12 := fact630 z; have f13 := fact623 s; have f14 := fact624 s; have f15 := fact613 s
  have f16 := fact646 p; have f17 := fact647 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddMiddleFace18 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact598 h; have f1 := fact599 h; have f2 := fact601 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact648 z; have f6 := fact623 s; have f7 := fact646 p
  have f8 := fact647 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace19 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 1)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact626 h; have f9 := fact632 h; have f10 := fact628 h; have f11 := fact644 g
  have f12 := fact629 g; have f13 := fact633 g; have f14 := fact622 z; have f15 := fact634 z
  have f16 := fact623 s; have f17 := fact624 s; have f18 := fact613 s; have f19 := fact646 p
  have f20 := fact647 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddMiddleFace20 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 1) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact626 h; have f9 := fact628 h; have f10 := fact637 g; have f11 := fact645 z
  have f12 := fact630 z; have f13 := fact623 s; have f14 := fact613 s; have f15 := fact646 p
  have f16 := fact647 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace21 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact648 z; have f6 := fact623 s; have f7 := fact646 p
  have f8 := fact647 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace22 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 2)
    (z : Outside false r (-1) true 1 4 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact601 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact617 h; have f7 := fact637 g
  have f8 := fact634 z; have f9 := fact623 s; have f10 := fact646 p; have f11 := fact647 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace23 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 3) : False := by
  have f0 := fact596 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact642 h; have f9 := fact626 h; have f10 := fact621 h; have f11 := fact639 g
  have f12 := fact623 s; have f13 := fact624 s; have f14 := fact613 s; have f15 := fact646 p
  have f16 := fact647 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace24 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (g : Outside false r (-1) true 1 3 3)
    (z : Outside false r (-1) true 1 4 2) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := g 0
  have bd8 := z 0
  have bd9 := s 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace25 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 3) : False := by
  have f0 := fact597 h; have f1 := fact598 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact601 h; have f5 := fact602 h; have f6 := fact603 h; have f7 := fact617 h
  have f8 := fact642 h; have f9 := fact621 h; have f10 := fact639 g; have f11 := fact623 s
  have f12 := fact613 s; have f13 := fact646 p; have f14 := fact647 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    Cover (fun i => (shape false r (-1) i).contains r true 1) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace0 h s p g z
    · exact reverseOddMiddleFace1 h g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace3 h s p g z
    · exact reverseOddMiddleFace4 h g z
    · exact reverseOddMiddleFace5 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace6 h s p g z
    · exact reverseOddMiddleFace7 h s p g z
    · exact reverseOddMiddleFace8 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace9 h s g z
    · exact reverseOddMiddleFace10 h s p g z
    · exact reverseOddMiddleFace11 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace12 h s p g
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace14 h g z
    · exact reverseOddMiddleFace15 h p g
    · exact reverseOddMiddleFace15 h p g
    · exact reverseOddMiddleFace16 h g z
    · exact reverseOddMiddleFace17 h s p g z
    · exact reverseOddMiddleFace18 h s p z
    · exact reverseOddMiddleFace19 h s p g z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace20 h s p g z
    · exact reverseOddMiddleFace21 h s p z
    · exact reverseOddMiddleFace22 h s p g z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace23 h s p g
    · exact reverseOddMiddleFace24 h s g z
    · exact reverseOddMiddleFace25 h s p g

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact651 h; have f3 := fact652 h
  have f4 := fact653 h; have f5 := fact654 h; have f6 := fact655 h; have f7 := fact656 g
  have f8 := fact657 g; have f9 := fact658 g; have f10 := fact659 z; have f11 := fact660 z
  have f12 := fact661 z; have f13 := fact662 s; have f14 := fact663 s; have f15 := fact664 p
  have f16 := fact665 p; have f17 := fact666 p; have f18 := fact667 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact650 h; have f1 := fact652 h; have f2 := fact668 h; have f3 := fact669 h
  have f4 := fact670 g; have f5 := fact671 z; have f6 := fact663 s; have f7 := fact666 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact651 h; have f3 := fact652 h
  have f4 := fact673 h; have f5 := fact674 z; have f6 := fact666 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact651 h; have f3 := fact675 h
  have f4 := fact676 h; have f5 := fact677 h; have f6 := fact652 h; have f7 := fact668 h
  have f8 := fact678 h; have f9 := fact679 h; have f10 := fact654 h; have f11 := fact655 h
  have f12 := fact680 h; have f13 := fact656 g; have f14 := fact657 g; have f15 := fact658 g
  have f16 := fact681 z; have f17 := fact662 s; have f18 := fact682 s; have f19 := fact683 s
  have f20 := fact663 s; have f21 := fact664 p; have f22 := fact665 p; have f23 := fact666 p
  have f24 := fact667 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact651 h; have f3 := fact652 h
  have f4 := fact673 h; have f5 := fact684 g; have f6 := fact659 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact652 h; have f5 := fact673 h; have f6 := fact668 h; have f7 := fact685 h
  have f8 := fact686 h; have f9 := fact687 h; have f10 := fact688 g; have f11 := fact689 g
  have f12 := fact690 z; have f13 := fact682 s; have f14 := fact683 s; have f15 := fact663 s
  have f16 := fact665 p; have f17 := fact666 p; have f18 := fact667 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact652 h; have f5 := fact691 h; have f6 := fact673 h; have f7 := fact668 h
  have f8 := fact685 h; have f9 := fact692 h; have f10 := fact687 h; have f11 := fact688 g
  have f12 := fact689 g; have f13 := fact693 z; have f14 := fact682 s; have f15 := fact683 s
  have f16 := fact663 s; have f17 := fact666 p; have f18 := fact667 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact650 h; have f1 := fact675 h; have f2 := fact652 h; have f3 := fact678 h
  have f4 := fact686 h; have f5 := fact694 g; have f6 := fact695 g; have f7 := fact696 g
  have f8 := fact659 z; have f9 := fact661 z; have f10 := fact683 s; have f11 := fact666 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact651 h; have f3 := fact677 h
  have f4 := fact652 h; have f5 := fact668 h; have f6 := fact685 h; have f7 := fact686 h
  have f8 := fact696 g; have f9 := fact690 z; have f10 := fact682 s; have f11 := fact683 s
  have f12 := fact663 s; have f13 := fact666 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddHighFace9 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact677 h; have f5 := fact652 h; have f6 := fact673 h; have f7 := fact696 g
  have f8 := fact693 z; have f9 := fact682 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace10 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 3)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact649 h; have f1 := fact650 h; have f2 := fact697 h; have f3 := fact672 h
  have f4 := fact651 h; have f5 := fact675 h; have f6 := fact677 h; have f7 := fact652 h
  have f8 := fact673 h; have f9 := fact678 h; have f10 := fact653 h; have f11 := fact669 h
  have f12 := fact679 h; have f13 := fact698 g; have f14 := fact699 g; have f15 := fact659 z
  have f16 := fact660 z; have f17 := fact662 s; have f18 := fact682 s; have f19 := fact663 s
  have f20 := fact700 p; have f21 := fact701 p; have f22 := fact702 p; have f23 := fact664 p
  have f24 := fact665 p; have f25 := fact666 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem reverseOddHighFace11 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (g : Outside false r (-1) true 2 3 3)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact652 h; have f3 := fact673 h
  have f4 := fact703 g; have f5 := fact671 z; have f6 := fact663 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace12 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 3)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact675 h; have f2 := fact677 h; have f3 := fact652 h
  have f4 := fact678 h; have f5 := fact679 h; have f6 := fact703 g; have f7 := fact699 g
  have f8 := fact681 z; have f9 := fact662 s; have f10 := fact663 s; have f11 := fact664 p
  have f12 := fact666 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddHighFace13 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Outside false r (-1) true 2 4 0) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact651 h; have f3 := fact652 h
  have f4 := fact673 h; have f5 := fact659 z; have f6 := fact704 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace14 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 0)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact652 h; have f3 := fact673 h
  have f4 := fact668 h; have f5 := fact670 g; have f6 := fact671 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace15 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact652 h; have f3 := fact673 h
  have f4 := fact668 h; have f5 := fact670 g; have f6 := fact704 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace16 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact649 h; have f1 := fact651 h; have f2 := fact691 h; have f3 := fact685 h
  have f4 := fact687 h; have f5 := fact705 g; have f6 := fact688 g; have f7 := fact706 z
  have f8 := fact690 z; have f9 := fact682 s; have f10 := fact683 s; have f11 := fact663 s
  have f12 := fact707 p; have f13 := fact708 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddHighFace17 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact649 h; have f1 := fact709 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact673 h; have f5 := fact710 h; have f6 := fact711 z; have f7 := fact682 s
  have f8 := fact663 s; have f9 := fact707 p; have f10 := fact708 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddHighFace18 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 1)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact709 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact691 h; have f5 := fact673 h; have f6 := fact668 h; have f7 := fact685 h
  have f8 := fact692 h; have f9 := fact687 h; have f10 := fact688 g; have f11 := fact689 g
  have f12 := fact681 z; have f13 := fact693 z; have f14 := fact682 s; have f15 := fact683 s
  have f16 := fact663 s; have f17 := fact707 p; have f18 := fact708 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddHighFace19 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 1) : False := by
  have f0 := fact649 h; have f1 := fact709 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact691 h; have f5 := fact673 h; have f6 := fact685 h; have f7 := fact687 h
  have f8 := fact696 g; have f9 := fact706 z; have f10 := fact690 z; have f11 := fact682 s
  have f12 := fact663 s; have f13 := fact707 p; have f14 := fact708 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddHighFace20 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact649 h; have f1 := fact709 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact673 h; have f5 := fact710 h; have f6 := fact694 g; have f7 := fact711 z
  have f8 := fact682 s; have f9 := fact683 s; have f10 := fact663 s; have f11 := fact707 p
  have f12 := fact708 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddHighFace21 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (z : Outside false r (-1) true 2 4 3) : False := by
  have f0 := fact649 h; have f1 := fact709 h; have f2 := fact672 h; have f3 := fact651 h
  have f4 := fact673 h; have f5 := fact696 g; have f6 := fact693 z; have f7 := fact682 s
  have f8 := fact707 p; have f9 := fact708 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace22 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 3) : False := by
  have f0 := fact649 h; have f1 := fact672 h; have f2 := fact673 h; have f3 := fact703 g
  have f4 := fact682 s; have f5 := fact663 s; have f6 := fact707 p; have f7 := fact708 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace23 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (g : Outside false r (-1) true 2 3 3)
    (z : Outside false r (-1) true 2 4 2) : False := by
  have f0 := fact650 h; have f1 := fact672 h; have f2 := fact652 h; have f3 := fact673 h
  have f4 := fact668 h; have f5 := fact698 g; have f6 := fact674 z; have f7 := fact683 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    Cover (fun i => (shape false r (-1) i).contains r true 2) := by
  intro s halves
  by_contra miss
  obtain ⟨missG,missZ⟩ := not_or.mp miss
  have valid := AltParentSharedBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) missG
  have nz := Shape.outside_bounds _ _ _ _ (valid 4) missZ
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace0 h s p g z
    · exact reverseOddHighFace1 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace3 h s p g z
    · exact reverseOddHighFace4 h g z
    · exact reverseOddHighFace5 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace6 h s p g z
    · exact reverseOddHighFace7 h s p g z
    · exact reverseOddHighFace8 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace9 h s g z
    · exact reverseOddHighFace10 h s p g z
    · exact reverseOddHighFace11 h s g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace14 h g z
    · exact reverseOddHighFace15 h p g
    · exact reverseOddHighFace15 h p g
    · exact reverseOddHighFace4 h g z
    · exact reverseOddHighFace16 h s p g z
    · exact reverseOddHighFace17 h s p z
    · exact reverseOddHighFace18 h s p g z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace19 h s p g z
    · exact reverseOddHighFace20 h s p g z
    · exact reverseOddHighFace21 h s p g z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace22 h s p g
    · exact reverseOddHighFace23 h s g z
    · exact reverseOddHighFace22 h s p g

/-- The standard copy and both head polygons have only the two common grandparents on their intersection. -/
theorem cover (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (reg : Regular r false sec)
    (sg : prev=1 ∨ prev= -1) (m : r.M ∣ r.S)
    (lat : ∀ i : Fin 5, (shape false r prev i.val).lattice r (orientation false prev) par sec) :
    Cover (fun i => (shape false r prev i).contains r par sec) := by
  have h : Frame false r prev par sec := ⟨reg,m,lat⟩
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentSharedTwoBounds
