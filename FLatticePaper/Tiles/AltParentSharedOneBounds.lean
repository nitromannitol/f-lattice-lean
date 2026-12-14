import FLatticePaper.Tiles.AltParentSharedBounds

/-! A point of the shared outer interface at a one exit belongs to one of its two common grandparents. -/

namespace FLatticePaper.Tiles.AltParentSharedOneBounds

open CorrectedRegisterDiagram CorrectedLevelTests AltParentSharedFrame AltParentSharedBounds
open scoped AltParentSharedBounds

section
open FLatticePaper.Farey

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [
      height, horizontal, shape, block, orientation, Shape.probe, Shape.line, Probe.line,
      Line.fact, bias, displacement, oldOdd, oldEven, inSector, Fin.ext_iff, Prod.smul_mk,
      mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact1 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact2 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact3 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact4 {r : Register} (b0 : Frame true r 1 false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact5 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact6 {r : Register} (b0 : Frame true r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact7 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact8 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : Frame true r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact10 {r : Register} (b0 : Frame true r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact11 {r : Register} (b0 : Frame true r 1 false 0) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact12 {r : Register} (b0 : Outside true r 1 false 0 3 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Outside true r 1 false 0 3 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.X - r.M + r.d < r.T + r.T - r.M := by
  normalize_fact b0 3

private theorem fact14 {r : Register} (b0 : Outside true r 1 false 0 3 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 2 * (r.X - r.M + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact15 {r : Register} (b0 : Outside true r 1 false 0 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact17 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Inside true r 1 false 0 1) :
    -2 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact19 {r : Register} (b0 : Inside true r 1 false 0 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact20 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact21 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact22 {r : Register} (b0 : Frame true r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact23 {r : Register} (b0 : Outside true r 1 false 0 4 1) :
    r.M + r.M ≤ 4 +
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n) + 2 * r.T :=
      by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact25 {r : Register} (b0 : Outside true r 1 false 0 4 2) :
    r.X ≤ 4 + (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact b0 0

private theorem fact26 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact27 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact28 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 2

private theorem fact29 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact30 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact31 {r : Register} (b0 : Outside true r 1 false 0 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - r.M + 2 * r.n) + r.M := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact34 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact35 {r : Register} (b0 : Frame true r 1 false 0) :
    0 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.Y -
      (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) < 0 ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.d ≤ 0
      ∨ r.M ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.d := by
  normalize_fact gap b0 2 0 0 0

private theorem fact36 {r : Register} (b0 : Frame true r 1 false 0) :
    r.T + r.T - r.M + r.n < r.X - r.M ∨ r.X - r.M < r.T + r.T - r.M + r.n ∨ r.Y - r.M + (r.d + r.n)
      + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact37 {r : Register} (b0 : Frame true r 1 false 0) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      + 2 * r.n - (r.M + r.M - 2 * r.T) < 1 ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))
      + (-r.d + -r.n) - 1 + r.T ≤ 0 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) +
      (-r.d + -r.n) - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact38 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T - r.M < r.Y - r.M + 2 * r.n ∨ 2 * (-1 + (r.n + r.d + (r.M - r.X))) < 0 := by
  normalize_fact b0 5

private theorem fact39 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T - r.M - (r.Y - r.M + 2 * r.n) < 2 ∨ 2 * (r.T + r.T - r.M) <
      -(2 * (-1 + (r.n + r.d + (r.M - r.X)))) := by
  normalize_fact b0 7

private theorem fact40 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n < 1 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact41 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n < 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact42 {r : Register} (b0 : Inside true r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact43 {r : Register} (b0 : Frame true r 1 false 0) :
    r.M < r.X ∨ r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0

private theorem fact44 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact45 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X < r.M ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact46 {r : Register} (b0 : Outside true r 1 false 0 3 2) :
    r.X - r.M < 1 ∨ 2 * r.T - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact47 {r : Register} (b0 : Outside true r 1 false 0 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.T -
      r.M < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d := by
  normalize_fact b0 4

private theorem fact48 {r : Register} (b0 : Frame true r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact49 {r : Register} (b0 : Outside true r 1 false 0 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact50 {r : Register} (b0 : Outside true r 1 false 0 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 1 ∨ r.M -
      r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d := by
  normalize_fact b0 6

private theorem fact51 {r : Register} (b0 : Frame true r 1 false 0) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2
      * r.n ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < r.M
      + r.M - 2 * r.T ∨ r.M +
      (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact52 {r : Register} (b0 : Outside true r 1 false 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact53 {r : Register} (b0 : Outside true r 1 false 0 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - r.M + (r.d + r.n) + 2 :=
      by
  normalize_fact b0 7

private theorem fact54 {r : Register} (b0 : Outside true r 1 false 0 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n) < 1 ∨ r.M -
      r.T < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact55 {r : Register} (b0 : Outside true r 1 false 0 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) := by
  normalize_fact b0 6

private theorem fact56 {r : Register} (b0 : Inside true r 1 false 0 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact57 {r : Register} (b0 : Inside true r 1 false 0 1) :
    -3 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + 3 * r.T ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact58 {r : Register} (b0 : Inside true r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact59 {r : Register} (b0 : Frame true r 1 false 0) :
    r.M - r.T + r.n < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < r.M - r.T + r.n ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y
      - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact60 {r : Register} (b0 : Outside true r 1 false 0 3 1) :
    2 * r.T - r.M - (r.Y - r.M + 2 * r.n) < 1 ∨ r.T + r.T - r.M <
      -(2 * (-1 + (r.n + r.d + (r.M - r.X)))) := by
  normalize_fact b0 6

private theorem fact61 {r : Register} (b0 : Outside true r 1 false 0 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2
      * r.n ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact62 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n < 3 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact63 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n < 2 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact64 {r : Register} (b0 : Inside true r 1 false 0 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact65 {r : Register} (b0 : Inside true r 1 false 0 2) :
    -3 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 3 *
      r.T ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact66 {r : Register} (b0 : Inside true r 1 false 0 2) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact67 {r : Register} (b0 : Inside true r 1 false 0 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact68 {r : Register} (b0 : Inside true r 1 false 0 2) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact69 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.Y + 2 * r.n < 4 + 2 * r.T ∨ r.X - r.M + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact70 {r : Register} (b0 : Inside true r 1 false 0 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + r.T ≤
      r.d := by
  normalize_fact b0 0 4

private theorem fact71 {r : Register} (b0 : Outside true r 1 false 0 4 3) :
    r.M - r.T - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) < -1 ∨ 2 * r.T -
      (r.M + r.M) < 1 -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact72 {r : Register} (b0 : Inside true r 1 false 0 2) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 4 *
      r.T ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact73 {r : Register} (b0 : Frame true r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact74 {r : Register} (b0 : Frame true r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact75 {r : Register} (b0 : Frame true r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact76 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact77 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact78 {r : Register} (b0 : Frame true r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact79 {r : Register} (b0 : Frame true r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact80 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact81 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact82 {r : Register} (b0 : Frame true r 1 false 1) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.Y - (r.M + -1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0
      ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 1 0 0 0

private theorem fact83 {r : Register} (b0 : Frame true r 1 false 1) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X -
      r.M + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact84 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - r.M + 2 * r.n < -1 ∨ r.M - (r.T + r.T) < -(2 * (r.X - r.M + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact85 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 2 * (r.X - r.M + (-r.d + -r.n)) < 0 := by
  normalize_fact b0 5

private theorem fact86 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.T + r.T - r.M < -(2 * (r.X - r.M + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact87 {r : Register} (b0 : Outside true r 1 false 1 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Outside true r 1 false 1 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < -2 ∨
      -(2 * (r.M - r.T)) < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) :=
      by
  normalize_fact b0 3

private theorem fact89 {r : Register} (b0 : Outside true r 1 false 1 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < 0 ∨ 0 < r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact90 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact91 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact92 {r : Register} (b0 : Inside true r 1 false 1 1) :
    -1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact93 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact94 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact95 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact96 {r : Register} (b0 : Frame true r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact97 {r : Register} (b0 : Outside true r 1 false 1 3 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Outside true r 1 false 1 4 1) :
    r.M + r.M ≤ 4 +
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact99 {r : Register} (b0 : Outside true r 1 false 1 4 2) :
    r.X ≤ 4 + (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Outside true r 1 false 1 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact101 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact102 {r : Register} (b0 : Frame true r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact103 {r : Register} (b0 : Frame true r 1 false 1) :
    r.T + r.T - r.M + r.n < r.X - r.M ∨ r.X - r.M < r.T + r.T - r.M + r.n ∨ r.Y - r.M + (r.d + r.n)
      + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact104 {r : Register} (b0 : Frame true r 1 false 1) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      + (r.d - r.n) - (r.M + r.M - 2 * r.T) < 1 ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 + r.T ≤ 0 ∨ r.M ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact105 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.T + r.T - r.M <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 6

private theorem fact106 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * (r.T + r.T - r.M) <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 7

private theorem fact107 {r : Register} (b0 : Outside true r 1 false 1 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 3 ∨ 3 * (r.T + r.T - r.M) <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 8

private theorem fact108 {r : Register} (b0 : Outside true r 1 false 1 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact109 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.Y + (r.d - r.n) < 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact110 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact111 {r : Register} (b0 : Frame true r 1 false 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) < r.M + r.M - 2 * r.T ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) +
      r.d ≤ 1 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact112 {r : Register} (b0 : Outside true r 1 false 1 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) := by
  normalize_fact b0 6

private theorem fact113 {r : Register} (b0 : Frame true r 1 false 1) :
    r.M < r.X ∨ r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0

private theorem fact114 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X < r.M ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact115 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X - r.M < 1 ∨ 2 * r.T - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact116 {r : Register} (b0 : Frame true r 1 false 1) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact117 {r : Register} (b0 : Outside true r 1 false 1 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact118 {r : Register} (b0 : Frame true r 1 false 1) :
    0 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) +
      2 * r.n < 0 ∨ r.X - (r.T + -1 + (r.M - r.T)) + (-r.d + -r.n) ≤ 0 ∨ r.M ≤ r.X -
      (r.T + -1 + (r.M - r.T)) + (-r.d + -r.n) := by
  normalize_fact gap b0 2 0 0 0

private theorem fact119 {r : Register} (b0 : Outside true r 1 false 1 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - r.M + (r.d + r.n) + 2 :=
      by
  normalize_fact b0 7

private theorem fact120 {r : Register} (b0 : Inside true r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Inside true r 1 false 1 1) :
    -4 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact122 {r : Register} (b0 : Inside true r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact123 {r : Register} (b0 : Outside true r 1 false 1 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < -1 ∨
      r.T - r.M < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d) := by
  normalize_fact b0 4

private theorem fact124 {r : Register} (b0 : Inside true r 1 false 1 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact125 {r : Register} (b0 : Inside true r 1 false 1 2) :
    -3 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact126 {r : Register} (b0 : Inside true r 1 false 1 2) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact127 {r : Register} (b0 : Inside true r 1 false 1 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact128 {r : Register} (b0 : Inside true r 1 false 1 2) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact129 {r : Register} (b0 : Outside true r 1 false 1 4 3) :
    r.M - r.T - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) < -1 ∨ 2 * r.T -
      (r.M + r.M) < 1 -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact130 {r : Register} (b0 : Inside true r 1 false 1 0) :
    1 < 2 * r.T - (r.Y + (r.d - r.n)) ∨ r.X - r.M + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact131 {r : Register} (b0 : Inside true r 1 false 1 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact132 {r : Register} (b0 : Outside true r 1 false 1 3 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact133 {r : Register} (b0 : Inside true r 1 false 1 2) :
    0 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact134 {r : Register} (b0 : Outside true r 1 false 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : Inside true r 1 false 1 2) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact136 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact137 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact138 {r : Register} (b0 : Frame true r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact139 {r : Register} (b0 : Frame true r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact140 {r : Register} (b0 : Frame true r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact141 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact142 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact143 {r : Register} (b0 : Frame true r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact144 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact145 {r : Register} (b0 : Frame true r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact146 {r : Register} (b0 : Frame true r 1 false 2) :
    0 < r.Y - (r.M + -1) + 2 * r.n ∨ r.Y - (r.M + -1) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ 0
      ∨ r.M ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 1 0 0 0

private theorem fact147 {r : Register} (b0 : Frame true r 1 false 2) :
    0 < r.Y - r.M + 2 * r.n ∨ r.Y - r.M + 2 * r.n < 0 ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X -
      r.M + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 0 (-1)

private theorem fact148 {r : Register} (b0 : Outside true r 1 false 2 3 0) :
    r.Y - r.M + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : Outside true r 1 false 2 3 0) :
    r.Y - r.M + 2 * r.n < 0 ∨ 2 * (r.X - r.M + (-r.d + -r.n)) < 0 := by
  normalize_fact b0 5

private theorem fact150 {r : Register} (b0 : Outside true r 1 false 2 3 0) :
    r.Y - r.M + 2 * r.n < 1 ∨ r.T + r.T - r.M < -(2 * (r.X - r.M + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact151 {r : Register} (b0 : Outside true r 1 false 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact152 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.M < 1 + r.X ∨ 2 * r.T ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact154 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X ≤ r.T + 4 + r.n + r.M := by
  normalize_fact b0 3 0

private theorem fact155 {r : Register} (b0 : Inside true r 1 false 2 1) :
    -1 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact156 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact157 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact158 {r : Register} (b0 : Outside true r 1 false 2 4 1) :
    r.M + r.M ≤ 4 +
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact159 {r : Register} (b0 : Frame true r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact160 {r : Register} (b0 : Frame true r 1 false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact161 {r : Register} (b0 : Outside true r 1 false 2 3 0) :
    r.Y - r.M + 2 * r.n < -1 ∨ r.M - (r.T + r.T) < -(2 * (r.X - r.M + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact162 {r : Register} (b0 : Outside true r 1 false 2 4 2) :
    r.X ≤ 4 + (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact b0 0

private theorem fact163 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact164 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact165 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 2

private theorem fact166 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.M < 2 + r.X ∨ 2 * (2 * r.T) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact167 {r : Register} (b0 : Outside true r 1 false 2 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact168 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - r.M + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact169 {r : Register} (b0 : Frame true r 1 false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact170 {r : Register} (b0 : Frame true r 1 false 2) :
    r.T + r.T - r.M + r.n < r.X - r.M ∨ r.X - r.M < r.T + r.T - r.M + r.n ∨ r.Y - r.M + (r.d + r.n)
      + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact171 {r : Register} (b0 : Frame true r 1 false 2) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      + (r.d - r.n) - (r.M + r.M - 2 * r.T) < 1 ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 + r.T ≤ 0 ∨ r.M ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact172 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 1 ∨ r.T + r.T - r.M <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 6

private theorem fact173 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 2 ∨ 2 * (r.T + r.T - r.M) <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 7

private theorem fact174 {r : Register} (b0 : Outside true r 1 false 2 3 1) :
    2 * r.T - r.M - (r.Y - r.M + (r.d - r.n)) < 3 ∨ 3 * (r.T + r.T - r.M) <
      -(2 * (-1 + (-r.d + (r.M - r.X)))) := by
  normalize_fact b0 8

private theorem fact175 {r : Register} (b0 : Outside true r 1 false 2 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact176 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.Y + (r.d - r.n) < 2 * r.T ∨ r.X - r.M + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact177 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact178 {r : Register} (b0 : Frame true r 1 false 2) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) < r.M + r.M - 2 * r.T ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) +
      r.d ≤ 1 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d - 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact179 {r : Register} (b0 : Outside true r 1 false 2 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) := by
  normalize_fact b0 6

private theorem fact180 {r : Register} (b0 : Inside true r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact181 {r : Register} (b0 : Frame true r 1 false 2) :
    r.M < r.X ∨ r.X < r.M ∨ r.Y ≤ 0 ∨ r.M ≤ r.Y := by
  normalize_fact gap b0 0 2 0 0

private theorem fact182 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X < r.M ∨ r.Y < r.M := by
  normalize_fact b0 5

private theorem fact183 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X - r.M < 1 ∨ 2 * r.T - r.M < r.M - r.Y := by
  normalize_fact b0 6

private theorem fact184 {r : Register} (b0 : Outside true r 1 false 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < -2 ∨
      -(2 * (r.M - r.T)) < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) :=
      by
  normalize_fact b0 3

private theorem fact185 {r : Register} (b0 : Outside true r 1 false 2 3 2) :
    r.X ≤ 4 + r.M := by
  normalize_fact b0 0

private theorem fact186 {r : Register} (b0 : Inside true r 1 false 2 1) :
    -2 < r.Y - (r.M + -1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact187 {r : Register} (b0 : Outside true r 1 false 2 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact188 {r : Register} (b0 : Outside true r 1 false 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < 0 ∨ 0 < r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact189 {r : Register} (b0 : Outside true r 1 false 2 3 3) :
    r.T + r.T - r.M - (r.X - r.M + -r.n) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - r.M + (r.d + r.n) + 2 :=
      by
  normalize_fact b0 7

private theorem fact190 {r : Register} (b0 : Inside true r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact191 {r : Register} (b0 : Outside true r 1 false 2 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < -1 ∨
      r.T - r.M < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d) := by
  normalize_fact b0 4

private theorem fact192 {r : Register} (b0 : Inside true r 1 false 2 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact193 {r : Register} (b0 : Inside true r 1 false 2 2) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact194 {r : Register} (b0 : Outside true r 1 false 2 4 3) :
    r.M - r.T - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + -r.n) < -1 ∨ 2 * r.T -
      (r.M + r.M) < 1 -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact195 {r : Register} (b0 : Inside true r 1 false 2 0) :
    1 < r.T - (r.X - r.M + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact196 {r : Register} (b0 : Inside true r 1 false 2 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact197 {r : Register} (b0 : Inside true r 1 false 2 2) :
    0 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact198 {r : Register} (b0 : Outside true r 1 false 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact199 {r : Register} (b0 : Inside true r 1 false 2 2) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + 2 * r.n ∨ r.n + r.d +
      (r.T + -1 + (r.M - r.T) - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact200 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact201 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact202 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact203 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact204 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact205 {r : Register} (b0 : Frame true r 1 true 0) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact206 {r : Register} (b0 : Outside true r 1 true 0 3 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.X - r.M + r.d < r.T + r.T - r.M := by
  normalize_fact b0 3

private theorem fact207 {r : Register} (b0 : Outside true r 1 true 0 3 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 2 * (r.X - r.M + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact208 {r : Register} (b0 : Outside true r 1 true 0 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ 4 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact210 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact211 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact212 {r : Register} (b0 : Inside true r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact213 {r : Register} (b0 : Inside true r 1 true 0 1) :
    -2 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact214 {r : Register} (b0 : Inside true r 1 true 0 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact215 {r : Register} (b0 : Inside true r 1 true 0 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact216 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact217 {r : Register} (b0 : Frame true r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact218 {r : Register} (b0 : Outside true r 1 true 0 3 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact219 {r : Register} (b0 : Outside true r 1 true 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact221 {r : Register} (b0 : Outside true r 1 true 0 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact222 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact223 {r : Register} (b0 : Frame true r 1 true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact224 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact225 {r : Register} (b0 : Frame true r 1 true 0) :
    r.T + r.T - r.M < r.X - r.M + r.n ∨ r.X - r.M + r.n < r.T + r.T - r.M ∨ r.Y - r.M + (-r.d - r.n)
      + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact226 {r : Register} (b0 : Frame true r 1 true 0) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      - (r.M + r.M - 2 * r.T) < 1 ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T
      ≤ 0 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact227 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T < r.Y ∨ 2 * (-1 + (r.M - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact228 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T - r.Y < 2 ∨ 2 * (r.T + r.T - r.M) < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 7

private theorem fact229 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y < 3 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact230 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y < 2 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact231 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact232 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact233 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact234 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact235 {r : Register} (b0 : Outside true r 1 true 0 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) < 2 ∨ 2 *
      (r.M + r.M - 2 * r.T) < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      + 2 * r.d := by
  normalize_fact b0 7

private theorem fact236 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact237 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact238 {r : Register} (b0 : Outside true r 1 true 0 3 2) :
    r.X - r.M + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - 2 * r.T) < r.M - r.Y := by
  normalize_fact b0 4

private theorem fact239 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ 3 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact240 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ 2 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact241 {r : Register} (b0 : Outside true r 1 true 0 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact242 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact243 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact244 {r : Register} (b0 : Outside true r 1 true 0 3 3) :
    r.T + r.T - r.M < r.X - r.M + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact245 {r : Register} (b0 : Outside true r 1 true 0 3 3) :
    r.T + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact246 {r : Register} (b0 : Outside true r 1 true 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact247 {r : Register} (b0 : Outside true r 1 true 0 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) <
      1 ∨ r.M - r.T < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) := by
  normalize_fact b0 6

private theorem fact248 {r : Register} (b0 : Frame true r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact249 {r : Register} (b0 : Frame true r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact250 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y < 4 + 2 * r.T ∨ r.X - r.M + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact251 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact252 {r : Register} (b0 : Frame true r 1 true 0) :
    r.T < r.X - (r.T + -1 + (r.M - r.T)) + r.n ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.n < r.T ∨ r.Y -
      (r.M + -1 + (2 * r.T - r.M) + 1) + (-r.d - r.n) + 1 ≤ -r.M ∨ 0 ≤ r.Y -
      (r.M + -1 + (2 * r.T - r.M) + 1) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 2 3 0 (-1)

private theorem fact253 {r : Register} (b0 : Frame true r 1 true 0) :
    r.M - r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n < r.M - r.T ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y
      - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact254 {r : Register} (b0 : Outside true r 1 true 0 3 1) :
    2 * r.T - r.Y < 1 ∨ r.T + r.T - r.M < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 6

private theorem fact255 {r : Register} (b0 : Outside true r 1 true 0 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 := by
  normalize_fact b0 5

private theorem fact256 {r : Register} (b0 : Inside true r 1 true 0 2) :
    r.Y ≤ r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact257 {r : Register} (b0 : Inside true r 1 true 0 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact258 {r : Register} (b0 : Inside true r 1 true 0 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact259 {r : Register} (b0 : Outside true r 1 true 0 4 3) :
    r.M - r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact260 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + r.T ≤
      r.d := by
  normalize_fact b0 0 4

private theorem fact261 {r : Register} (b0 : Frame true r 1 true 0) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨
      r.M + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) ≤ 1 ∨ 1 ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact262 {r : Register} (b0 : Inside true r 1 true 0 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact263 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 4 *
      r.T ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact264 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -3 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 3 *
      r.T ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact265 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact266 {r : Register} (b0 : Frame true r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact267 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact268 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact269 {r : Register} (b0 : Frame true r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact270 {r : Register} (b0 : Frame true r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact271 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact272 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact273 {r : Register} (b0 : Frame true r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact274 {r : Register} (b0 : Frame true r 1 true 1) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact275 {r : Register} (b0 : Outside true r 1 true 1 3 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.X - r.M + r.d < r.T + r.T - r.M := by
  normalize_fact b0 3

private theorem fact276 {r : Register} (b0 : Outside true r 1 true 1 3 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 2 * (r.X - r.M + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact277 {r : Register} (b0 : Outside true r 1 true 1 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact278 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -1 < r.X - r.M + (r.d + -r.n) ∨ 2 * r.T ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact279 {r : Register} (b0 : Inside true r 1 true 1 1) :
    -2 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact280 {r : Register} (b0 : Inside true r 1 true 1 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact281 {r : Register} (b0 : Inside true r 1 true 1 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact282 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact283 {r : Register} (b0 : Frame true r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact284 {r : Register} (b0 : Frame true r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact285 {r : Register} (b0 : Outside true r 1 true 1 3 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Outside true r 1 true 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact287 {r : Register} (b0 : Outside true r 1 true 1 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact288 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact289 {r : Register} (b0 : Frame true r 1 true 1) :
    r.T + r.T - r.M < r.X - r.M + r.n ∨ r.X - r.M + r.n < r.T + r.T - r.M ∨ r.Y - r.M + (-r.d - r.n)
      + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact290 {r : Register} (b0 : Frame true r 1 true 1) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      - (r.M + r.M - 2 * r.T) < 1 ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T
      ≤ 0 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact291 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T < r.Y ∨ 2 * (-1 + (r.M - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact292 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T - r.Y < 2 ∨ 2 * (r.T + r.T - r.M) < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 7

private theorem fact293 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact294 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact295 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact296 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact297 {r : Register} (b0 : Outside true r 1 true 1 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) < 2 ∨ 2 *
      (r.M + r.M - 2 * r.T) < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      + 2 * r.d := by
  normalize_fact b0 7

private theorem fact298 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - r.M + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact299 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - r.M + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M - r.Y := by
  normalize_fact b0 5

private theorem fact300 {r : Register} (b0 : Outside true r 1 true 1 3 2) :
    r.X - r.M + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - 2 * r.T) < r.M - r.Y := by
  normalize_fact b0 4

private theorem fact301 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ 4 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact302 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ 3 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact303 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ 2 * (2 * r.T) ≤ r.Y + 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact304 {r : Register} (b0 : Outside true r 1 true 1 3 3) :
    r.T + r.T - r.M < r.X - r.M + r.n ∨ 0 < r.Y - r.M + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact305 {r : Register} (b0 : Outside true r 1 true 1 3 3) :
    r.T + r.T - r.M - (r.X - r.M + r.n) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact306 {r : Register} (b0 : Outside true r 1 true 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact307 {r : Register} (b0 : Outside true r 1 true 1 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) <
      1 ∨ r.M - r.T < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) := by
  normalize_fact b0 6

private theorem fact308 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact309 {r : Register} (b0 : Inside true r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact310 {r : Register} (b0 : Frame true r 1 true 1) :
    r.T < r.X - (r.T + -1 + (r.M - r.T)) + r.n ∨ r.X - (r.T + -1 + (r.M - r.T)) + r.n < r.T ∨ r.Y -
      (r.M + -1 + (2 * r.T - r.M) + 1) + (-r.d - r.n) + 1 ≤ -r.M ∨ 0 ≤ r.Y -
      (r.M + -1 + (2 * r.T - r.M) + 1) + (-r.d - r.n) + 1 := by
  normalize_fact gap b0 2 3 0 (-1)

private theorem fact311 {r : Register} (b0 : Frame true r 1 true 1) :
    r.M - r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n < r.M - r.T ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y
      - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact312 {r : Register} (b0 : Outside true r 1 true 1 3 1) :
    2 * r.T - r.Y < 1 ∨ r.T + r.T - r.M < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 6

private theorem fact313 {r : Register} (b0 : Outside true r 1 true 1 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 := by
  normalize_fact b0 5

private theorem fact314 {r : Register} (b0 : Inside true r 1 true 1 2) :
    r.Y ≤ r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact315 {r : Register} (b0 : Inside true r 1 true 1 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact316 {r : Register} (b0 : Inside true r 1 true 1 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact317 {r : Register} (b0 : Outside true r 1 true 1 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact318 {r : Register} (b0 : Inside true r 1 true 1 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + r.T ≤
      r.d := by
  normalize_fact b0 0 4

private theorem fact319 {r : Register} (b0 : Outside true r 1 true 1 4 3) :
    r.M - r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact320 {r : Register} (b0 : Frame true r 1 true 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨
      r.M + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) ≤ 1 ∨ 1 ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact321 {r : Register} (b0 : Inside true r 1 true 1 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact322 {r : Register} (b0 : Inside true r 1 true 1 2) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact323 {r : Register} (b0 : Frame true r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact324 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact325 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact326 {r : Register} (b0 : Frame true r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact327 {r : Register} (b0 : Frame true r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact328 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact329 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact330 {r : Register} (b0 : Frame true r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact331 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.Y - (r.M + -1) + (r.d - r.n) < 0 ∨ r.X - r.T + r.d ≤ 0 ∨
      r.M ≤ r.X - r.T + r.d := by
  normalize_fact gap b0 1 0 0 0

private theorem fact332 {r : Register} (b0 : Outside true r 1 true 2 3 0) :
    r.Y - r.M + (r.d - r.n) < -2 ∨ r.X - r.M + r.d < r.T + r.T - r.M := by
  normalize_fact b0 3

private theorem fact333 {r : Register} (b0 : Outside true r 1 true 2 3 0) :
    r.Y - r.M + (r.d - r.n) < 0 ∨ 2 * (r.X - r.M + r.d) < 0 := by
  normalize_fact b0 5

private theorem fact334 {r : Register} (b0 : Outside true r 1 true 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact335 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 < r.X - r.M + r.n ∨ 4 * (2 * r.T) + (r.n + r.d) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact336 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -1 < r.X - r.M + r.n ∨ 2 * r.T + (r.n + r.d) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact337 {r : Register} (b0 : Inside true r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact338 {r : Register} (b0 : Inside true r 1 true 2 1) :
    -2 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact339 {r : Register} (b0 : Inside true r 1 true 2 1) :
    -1 < r.Y - (r.M + -1) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact340 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact341 {r : Register} (b0 : Inside true r 1 true 2 1) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact342 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact343 {r : Register} (b0 : Frame true r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact344 {r : Register} (b0 : Outside true r 1 true 2 3 0) :
    r.Y - r.M + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact345 {r : Register} (b0 : Outside true r 1 true 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact346 {r : Register} (b0 : Outside true r 1 true 2 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact347 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact348 {r : Register} (b0 : Outside true r 1 true 2 4 3) :
    r.M ≤ 4 + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n)) + r.T := by
  normalize_fact b0 0

private theorem fact349 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact350 {r : Register} (b0 : Frame true r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact351 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact352 {r : Register} (b0 : Frame true r 1 true 2) :
    r.T + r.T - r.M < r.X - r.M + (r.d + -r.n) ∨ r.X - r.M + (r.d + -r.n) < r.T + r.T - r.M ∨ r.Y -
      r.M + 2 * r.d + 2 ≤ 0 ∨ r.M ≤ r.Y - r.M + 2 * r.d + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact353 {r : Register} (b0 : Frame true r 1 true 2) :
    1 < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) -
      (r.M + r.M - 2 * r.T) ∨ r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))
      - (r.M + r.M - 2 * r.T) < 1 ∨ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T
      ≤ 0 ∨ r.M ≤ r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) - 1 + r.T := by
  normalize_fact gap b0 4 1 1 0

private theorem fact354 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T < r.Y ∨ 2 * (-1 + (r.M - r.X)) < 0 := by
  normalize_fact b0 5

private theorem fact355 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T - r.Y < 2 ∨ 2 * (r.T + r.T - r.M) < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 7

private theorem fact356 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.Y < 1 + 2 * r.T ∨ r.X - r.M + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact357 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.Y < 2 * r.T ∨ r.X - r.M + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact358 {r : Register} (b0 : Frame true r 1 true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact359 {r : Register} (b0 : Outside true r 1 true 2 4 2) :
    r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.n < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact360 {r : Register} (b0 : Frame true r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact361 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.X - r.M + r.n ∨ r.X - r.M + r.n < 0 ∨ r.Y + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y + (-r.d - r.n) :=
      by
  normalize_fact gap b0 0 2 0 0

private theorem fact362 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - r.M + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact363 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - r.M + r.n < 0 ∨ 0 < r.n + r.d + (r.M - r.Y) := by
  normalize_fact b0 5

private theorem fact364 {r : Register} (b0 : Outside true r 1 true 2 3 2) :
    r.X - r.M + r.n < 1 ∨ 2 * r.T - r.M < r.n + r.d + (r.M - r.Y) := by
  normalize_fact b0 6

private theorem fact365 {r : Register} (b0 : Outside true r 1 true 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.T -
      r.M < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d := by
  normalize_fact b0 4

private theorem fact366 {r : Register} (b0 : Frame true r 1 true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact367 {r : Register} (b0 : Outside true r 1 true 2 3 3) :
    r.T + r.T - r.M - (r.X - r.M + (r.d + -r.n)) < 1 ∨ 2 * r.T - r.M < r.Y - r.M + 2 * r.d + 2 := by
  normalize_fact b0 6

private theorem fact368 {r : Register} (b0 : Outside true r 1 true 2 4 0) :
    r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < 1 ∨ r.M -
      r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + r.d := by
  normalize_fact b0 6

private theorem fact369 {r : Register} (b0 : Frame true r 1 true 2) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨
      r.M + (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) ≤ 1 ∨ 1 ≤ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) := by
  normalize_fact gap b0 4 1 0 (-1)

private theorem fact370 {r : Register} (b0 : Outside true r 1 true 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : Outside true r 1 true 2 3 3) :
    r.T + r.T - r.M - (r.X - r.M + (r.d + -r.n)) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - r.M + 2 * r.d + 2
      := by
  normalize_fact b0 7

private theorem fact372 {r : Register} (b0 : Outside true r 1 true 2 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T)))) <
      1 ∨ r.M - r.T < 1 - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1))) := by
  normalize_fact b0 6

private theorem fact373 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact374 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact375 {r : Register} (b0 : Inside true r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact376 {r : Register} (b0 : Frame true r 1 true 2) :
    r.M - r.T < r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) ∨ r.X -
      (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n) < r.M - r.T ∨ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y -
      (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0

private theorem fact377 {r : Register} (b0 : Outside true r 1 true 2 3 1) :
    2 * r.T - r.Y < 1 ∨ r.T + r.T - r.M < -(2 * (-1 + (r.M - r.X))) := by
  normalize_fact b0 6

private theorem fact378 {r : Register} (b0 : Outside true r 1 true 2 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) ∨
      r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) < 1 := by
  normalize_fact b0 5

private theorem fact379 {r : Register} (b0 : Inside true r 1 true 2 0) :
    1 < r.T - (r.X - r.M + (r.d + -r.n)) ∨ r.Y + 2 * r.d + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact380 {r : Register} (b0 : Inside true r 1 true 2 2) :
    r.Y ≤ r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1) := by
  normalize_fact b0 1 0

private theorem fact381 {r : Register} (b0 : Inside true r 1 true 2 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact382 {r : Register} (b0 : Inside true r 1 true 2 2) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact383 {r : Register} (b0 : Inside true r 1 true 2 2) :
    -1 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + r.T ≤
      r.d := by
  normalize_fact b0 0 4

private theorem fact384 {r : Register} (b0 : Outside true r 1 true 2 4 3) :
    r.M - r.T - (r.X - (r.T + (r.T + r.T - r.M + -1 + (r.M - r.T) - 1)) + (r.d + -r.n)) < -1 ∨ 2 *
      r.T - (r.M + r.M) < 1 -
      (r.Y - (r.M + -1 + (-2 + (2 * r.T - r.M) + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact385 {r : Register} (b0 : Inside true r 1 true 2 2) :
    -3 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 3 *
      r.T ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact386 {r : Register} (b0 : Inside true r 1 true 2 2) :
    -2 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact387 {r : Register} (b0 : Inside true r 1 true 2 2) :
    -4 < r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) ∨ r.T + -1 + (r.M - r.T) - r.X + 4 *
      r.T ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact388 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact389 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact390 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact391 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact392 {r : Register} (b0 : Frame true r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact393 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact394 {r : Register} (b0 : Frame true r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact395 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact396 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact397 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ 2 * r.T ∨ 2 * r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 2 (-1)

private theorem fact398 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact399 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T + r.T - r.M < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 6

private theorem fact400 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact401 {r : Register} (b0 : Outside true r (-1) false 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 8

private theorem fact402 {r : Register} (b0 : Outside true r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact403 {r : Register} (b0 : Outside true r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -3 ∨ r.d < r.M -
      r.T + (1 - (r.M - r.T) + 1) - r.X + 3 * (r.M - r.T) := by
  normalize_fact b0 2

private theorem fact404 {r : Register} (b0 : Outside true r (-1) false 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.d +
      (r.T - r.M) < r.M - r.T + (1 - (r.M - r.T) + 1) - r.X := by
  normalize_fact b0 4

private theorem fact405 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact406 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact407 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.Y - (r.M - 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact408 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact409 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact410 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact411 {r : Register} (b0 : Outside true r (-1) false 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n) + 2 *
      r.T := by
  normalize_fact b0 0

private theorem fact412 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact413 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact414 {r : Register} (b0 : Outside true r (-1) false 0 4 2) :
    r.X ≤ 4 + (r.M - r.T + (1 - (r.M - r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact415 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact416 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T) ∨ r.X - (r.M - r.T) < r.T + r.T - r.M + r.n ∨ r.Y -
      (r.M - 1) + (r.d + r.n) ≤ 2 ∨ r.M ≤ r.Y - (r.M - 1) + (r.d + r.n) - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact417 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact418 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact419 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact420 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) + r.M := by
  normalize_fact b0 0

private theorem fact421 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ r.M - 1 ∨ r.M ≤ r.Y - (r.M - 1) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact422 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ∨
      r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < r.M + r.M - 2 * r.T
      ∨ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (-r.d + -r.n) + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact423 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + 2 * r.n) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact424 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact425 {r : Register} (b0 : Outside true r (-1) false 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.T + r.T - r.M < 2 *
      (1 - (r.X - (r.M - r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 6

private theorem fact426 {r : Register} (b0 : Outside true r (-1) false 0 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n)
      < 1 ∨ r.M - r.T < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact427 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.Y + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact428 {r : Register} (b0 : Frame true r (-1) false 0) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.Y - 2 * r.T + (r.d - r.n) < 0 ∨ r.X -
      (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d :=
      by
  normalize_fact gap b0 2 0 0 0

private theorem fact429 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 * r.T - r.M < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 2 * r.T - r.M ∨ r.M +
      (r.X - (r.M - r.T) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact430 {r : Register} (b0 : Outside true r (-1) false 0 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) <
      r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact431 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact432 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact433 {r : Register} (b0 : Outside true r (-1) false 0 3 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact434 {r : Register} (b0 : Outside true r (-1) false 0 3 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact435 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact436 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact437 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact438 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact439 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact440 {r : Register} (b0 : Outside true r (-1) false 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact441 {r : Register} (b0 : Outside true r (-1) false 0 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact442 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    -2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact443 {r : Register} (b0 : Inside true r (-1) false 0 1) :
    -1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact444 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact445 {r : Register} (b0 : Outside true r (-1) false 0 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ∨
      0 < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact446 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact447 {r : Register} (b0 : Frame true r (-1) false 0) :
    r.M - r.T + 1 + (r.T - r.M) < r.X ∨ r.X < r.M - r.T + 1 + (r.T - r.M) ∨ r.M + r.Y ≤ 2 * r.T ∨ 2
      * r.T ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact448 {r : Register} (b0 : Outside true r (-1) false 0 4 2) :
    r.X < r.M - r.T + (1 - (r.M - r.T) + 1) ∨ r.Y < r.M - 1 +
      (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) := by
  normalize_fact b0 5

private theorem fact449 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.Y + 2 * r.n < 2 * r.T ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact450 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact451 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact452 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.Y - 2 * r.T + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact453 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact454 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact455 {r : Register} (b0 : Outside true r (-1) false 0 3 2) :
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact456 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact457 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact458 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact459 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact460 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact461 {r : Register} (b0 : Frame true r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact462 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact463 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact464 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact465 {r : Register} (b0 : Frame true r (-1) false 1) :
    1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.M +
      (r.X - (r.M - r.T) + (-r.d + -r.n)) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact466 {r : Register} (b0 : Outside true r (-1) false 1 3 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact467 {r : Register} (b0 : Outside true r (-1) false 1 3 0) :
    r.Y - (r.M - 1) + 2 * r.n < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact468 {r : Register} (b0 : Outside true r (-1) false 1 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact469 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact470 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact471 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact472 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact473 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact474 {r : Register} (b0 : Frame true r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact475 {r : Register} (b0 : Outside true r (-1) false 1 3 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact476 {r : Register} (b0 : Outside true r (-1) false 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) +
      2 * r.T := by
  normalize_fact b0 0

private theorem fact477 {r : Register} (b0 : Outside true r (-1) false 1 4 2) :
    r.X ≤ 4 + (r.M - r.T + (1 - (r.M - r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact478 {r : Register} (b0 : Frame true r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact479 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact480 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact481 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ r.M - 1 ∨ r.M ≤ r.Y - (r.M - 1) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact482 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) <
      r.M + r.M - 2 * r.T ∨ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact483 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < -2 ∨ -(2 * (r.T + r.T - r.M)) < 2 *
      (1 - (r.X - (r.M - r.T) + r.d)) := by
  normalize_fact b0 3

private theorem fact484 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact485 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact486 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.Y + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact487 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact488 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact489 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact490 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact491 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact492 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact493 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact494 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) < 2 ∨ 2 * (r.M + r.M - 2 * r.T) <
      r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact495 {r : Register} (b0 : Outside true r (-1) false 1 3 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact496 {r : Register} (b0 : Outside true r (-1) false 1 3 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact497 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact498 {r : Register} (b0 : Outside true r (-1) false 1 3 2) :
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Outside true r (-1) false 1 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < 2 ∨ 2 *
      (r.M - r.T) < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact500 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact501 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact502 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact503 {r : Register} (b0 : Outside true r (-1) false 1 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact504 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact505 {r : Register} (b0 : Outside true r (-1) false 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T) + r.d)) := by
  normalize_fact b0 4

private theorem fact506 {r : Register} (b0 : Outside true r (-1) false 1 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < 1 ∨ r.M - r.T
      < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact507 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact508 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact509 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact510 {r : Register} (b0 : Frame true r (-1) false 1) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.Y - 2 * r.T + 2 * r.n < 0 ∨ r.X - (r.M - r.T + 1 + (r.T - r.M))
      + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) := by
  normalize_fact gap b0 2 0 0 (-1)

private theorem fact511 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.M - r.T + 1 + (r.T - r.M) < r.X ∨ r.X < r.M - r.T + 1 + (r.T - r.M) ∨ r.M + r.Y ≤ 2 * r.T ∨ 2
      * r.T ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact512 {r : Register} (b0 : Outside true r (-1) false 1 4 2) :
    r.X < r.M - r.T + (1 - (r.M - r.T) + 1) ∨ r.Y < r.M - 1 +
      (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) := by
  normalize_fact b0 5

private theorem fact513 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    -4 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -(4 * r.T)
      := by
  normalize_fact b0 0 1

private theorem fact514 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact515 {r : Register} (b0 : Outside true r (-1) false 1 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact516 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact517 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 * r.T - r.M ∨
      r.X - (r.M - r.T) + r.d ≤ 1 ∨ r.M ≤ r.X - (r.M - r.T) + r.d - 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact518 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact519 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact520 {r : Register} (b0 : Frame true r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact521 {r : Register} (b0 : Frame true r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact522 {r : Register} (b0 : Frame true r (-1) false 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact523 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact524 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact525 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact526 {r : Register} (b0 : Frame true r (-1) false 2) :
    1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 1 ∨ r.M +
      (r.X - (r.M - r.T) + (-r.d + -r.n)) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact527 {r : Register} (b0 : Outside true r (-1) false 2 3 0) :
    r.Y - (r.M - 1) + 2 * r.n < 0 ∨ 0 < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact528 {r : Register} (b0 : Outside true r (-1) false 2 3 0) :
    r.Y - (r.M - 1) + 2 * r.n < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 7

private theorem fact529 {r : Register} (b0 : Outside true r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact530 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.X < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact531 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    -1 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact532 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    0 < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact533 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact534 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact535 {r : Register} (b0 : Frame true r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact536 {r : Register} (b0 : Outside true r (-1) false 2 3 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact537 {r : Register} (b0 : Outside true r (-1) false 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) +
      2 * r.T := by
  normalize_fact b0 0

private theorem fact538 {r : Register} (b0 : Outside true r (-1) false 2 4 2) :
    r.X ≤ 4 + (r.M - r.T + (1 - (r.M - r.T) + 1)) := by
  normalize_fact b0 0

private theorem fact539 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact540 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M - r.T < r.X ∨ r.X < r.M - r.T ∨ r.Y ≤ r.M - 1 ∨ r.M ≤ r.Y - (r.M - 1) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact541 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) +
      (r.d - r.n) ∨ r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) <
      r.M + r.M - 2 * r.T ∨ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 ≤ 0 ∨ r.M ≤ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact542 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < -2 ∨ -(2 * (r.T + r.T - r.M)) < 2 *
      (1 - (r.X - (r.M - r.T) + r.d)) := by
  normalize_fact b0 3

private theorem fact543 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact544 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact545 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact546 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact547 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 4

private theorem fact548 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.X < 4 + r.T + r.n ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact549 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.X < 3 + r.T + r.n ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact550 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.X < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact551 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact552 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact553 {r : Register} (b0 : Outside true r (-1) false 2 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + -r.n) + r.T := by
  normalize_fact b0 0

private theorem fact554 {r : Register} (b0 : Outside true r (-1) false 2 3 2) :
    r.X < r.M - r.T ∨ r.M - 1 < r.Y := by
  normalize_fact b0 5

private theorem fact555 {r : Register} (b0 : Outside true r (-1) false 2 3 2) :
    r.X - (r.M - r.T) < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact556 {r : Register} (b0 : Outside true r (-1) false 2 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 * r.n < 0 ∨ 0 < r.n + r.d +
      (r.M - r.T + (1 - (r.M - r.T) + 1) - r.X) := by
  normalize_fact b0 5

private theorem fact557 {r : Register} (b0 : Frame true r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact558 {r : Register} (b0 : Outside true r (-1) false 2 3 2) :
    r.X ≤ 4 + (r.M - r.T) := by
  normalize_fact b0 0

private theorem fact559 {r : Register} (b0 : Outside true r (-1) false 2 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < 2 ∨ 2 *
      (r.M - r.T) < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact560 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact561 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T - r.M + r.n < r.X - (r.M - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 := by
  normalize_fact b0 5

private theorem fact562 {r : Register} (b0 : Outside true r (-1) false 2 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + -r.n) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact563 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact564 {r : Register} (b0 : Outside true r (-1) false 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ r.M - (r.T + r.T) < 2 *
      (1 - (r.X - (r.M - r.T) + r.d)) := by
  normalize_fact b0 4

private theorem fact565 {r : Register} (b0 : Outside true r (-1) false 2 4 1) :
    r.M + r.M - 2 * r.T -
      (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n)) < 1 ∨ r.M - r.T
      < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact566 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact567 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact568 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact569 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M - r.T + 1 + (r.T - r.M) < r.X ∨ r.X < r.M - r.T + 1 + (r.T - r.M) ∨ r.M + r.Y ≤ 2 * r.T ∨ 2
      * r.T ≤ r.Y := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact570 {r : Register} (b0 : Outside true r (-1) false 2 4 2) :
    r.X < r.M - r.T + (1 - (r.M - r.T) + 1) ∨ r.Y < r.M - 1 +
      (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) := by
  normalize_fact b0 5

private theorem fact571 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact572 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact573 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact574 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    0 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact575 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.T - r.M < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 * r.T - r.M ∨
      r.X - (r.M - r.T) + r.d ≤ 1 ∨ r.M ≤ r.X - (r.M - r.T) + r.d - 1 := by
  normalize_fact gap b0 3 1 0 0

private theorem fact576 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    -4 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -(4 * r.T)
      := by
  normalize_fact b0 0 1

private theorem fact577 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    -2 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -(2 * r.T)
      := by
  normalize_fact b0 0 3

private theorem fact578 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact579 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact580 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact581 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact582 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact583 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact584 {r : Register} (b0 : Frame true r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact585 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact586 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ 2 * r.T ∨ 2 * r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 2 (-1)

private theorem fact587 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact588 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T + r.T - r.M < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 6

private theorem fact589 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact590 {r : Register} (b0 : Outside true r (-1) true 0 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 8

private theorem fact591 {r : Register} (b0 : Outside true r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact592 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact593 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact594 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X + r.n < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact595 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact596 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact597 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact598 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact599 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact600 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact601 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact602 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact603 {r : Register} (b0 : Frame true r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact604 {r : Register} (b0 : Outside true r (-1) true 0 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact605 {r : Register} (b0 : Outside true r (-1) true 0 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact606 {r : Register} (b0 : Outside true r (-1) true 0 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact607 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.X + r.n < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact608 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) + r.M := by
  normalize_fact b0 0

private theorem fact609 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1))
      + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact610 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.X - (r.M - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact611 {r : Register} (b0 : Outside true r (-1) true 0 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) < 1 ∨ r.M
      - r.T < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 6

private theorem fact612 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.Y < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact613 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact614 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact615 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact616 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact617 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * r.T - r.M ∨ r.M + (r.X - (r.M - r.T)) ≤
      1 ∨ 1 ≤ r.X - (r.M - r.T) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact618 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < -1 ∨ r.M - (r.T + r.T) < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 4

private theorem fact619 {r : Register} (b0 : Outside true r (-1) true 0 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < 1 ∨ r.T + r.T - r.M < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 6

private theorem fact620 {r : Register} (b0 : Outside true r (-1) true 0 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact621 {r : Register} (b0 : Frame true r (-1) true 0) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) +
      2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact622 {r : Register} (b0 : Outside true r (-1) true 0 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact623 {r : Register} (b0 : Outside true r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.d +
      (r.T - r.M) < r.M - r.T + (1 - (r.M - r.T) + 1) - r.X := by
  normalize_fact b0 4

private theorem fact624 {r : Register} (b0 : Outside true r (-1) true 0 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact625 {r : Register} (b0 : Outside true r (-1) true 0 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact626 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact627 {r : Register} (b0 : Frame true r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact628 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact629 {r : Register} (b0 : Frame true r (-1) true 0) :
    r.T < r.X + r.n ∨ r.X + r.n < r.T ∨ r.Y + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 0 3 0 0

private theorem fact630 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact631 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + r.n) < 1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (r.M - 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact632 {r : Register} (b0 : Outside true r (-1) true 0 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -3 ∨ r.d < r.M -
      r.T + (1 - (r.M - r.T) + 1) - r.X + 3 * (r.M - r.T) := by
  normalize_fact b0 2

private theorem fact633 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact634 {r : Register} (b0 : Outside true r (-1) true 0 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ 0 < r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 5

private theorem fact635 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact636 {r : Register} (b0 : Outside true r (-1) true 0 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n) < -1 ∨ 2 * r.d +
      (2 * r.T - (r.M + r.M)) < r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) - r.Y := by
  normalize_fact b0 4

private theorem fact637 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact638 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact639 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact640 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact641 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact642 {r : Register} (b0 : Outside true r (-1) true 0 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact643 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact644 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact645 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact646 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact647 {r : Register} (b0 : Frame true r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact648 {r : Register} (b0 : Frame true r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact649 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact650 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact651 {r : Register} (b0 : Frame true r (-1) true 1) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact652 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ 2 * r.T ∨ 2 * r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 2 (-1)

private theorem fact653 {r : Register} (b0 : Outside true r (-1) true 1 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact654 {r : Register} (b0 : Outside true r (-1) true 1 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T + r.T - r.M < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 6

private theorem fact655 {r : Register} (b0 : Outside true r (-1) true 1 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact656 {r : Register} (b0 : Outside true r (-1) true 1 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 8

private theorem fact657 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact658 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -3 ∨ r.d < r.M -
      r.T + (1 - (r.M - r.T) + 1) - r.X + 3 * (r.M - r.T) := by
  normalize_fact b0 2

private theorem fact659 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.d +
      (r.T - r.M) < r.M - r.T + (1 - (r.M - r.T) + 1) - r.X := by
  normalize_fact b0 4

private theorem fact660 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact661 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.X + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact662 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.X + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact663 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact664 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact665 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact666 {r : Register} (b0 : Frame true r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact667 {r : Register} (b0 : Outside true r (-1) true 1 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact668 {r : Register} (b0 : Outside true r (-1) true 1 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact669 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) + r.M := by
  normalize_fact b0 0

private theorem fact670 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact671 {r : Register} (b0 : Frame true r (-1) true 1) :
    0 < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < 0 ∨ r.Y - (r.M - 1) +
      2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact672 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1))
      + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact673 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < -1 ∨ r.M - (r.T + r.T) < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 4

private theorem fact674 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.X - (r.M - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact675 {r : Register} (b0 : Outside true r (-1) true 1 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < 1 ∨ r.T + r.T - r.M < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 6

private theorem fact676 {r : Register} (b0 : Outside true r (-1) true 1 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) < 1 ∨ r.M
      - r.T < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 6

private theorem fact677 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.Y < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact678 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact679 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact680 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact681 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * r.T - r.M ∨ r.M + (r.X - (r.M - r.T)) ≤
      1 ∨ 1 ≤ r.X - (r.M - r.T) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact682 {r : Register} (b0 : Outside true r (-1) true 1 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n) + r.T := by
  normalize_fact b0 0

private theorem fact683 {r : Register} (b0 : Outside true r (-1) true 1 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n) < 1 ∨ r.M + r.M - 2 * r.T < r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact684 {r : Register} (b0 : Outside true r (-1) true 1 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact685 {r : Register} (b0 : Outside true r (-1) true 1 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact686 {r : Register} (b0 : Outside true r (-1) true 1 3 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * r.T - r.M) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact687 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.T < r.X + r.n ∨ r.X + r.n < r.T ∨ r.Y + (-r.d - r.n) ≤ 1 ∨ r.M ≤ r.Y + (-r.d - r.n) - 1 := by
  normalize_fact gap b0 0 3 0 0

private theorem fact688 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 2 := by
  normalize_fact b0 5

private theorem fact689 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + r.n) < 1 ∨ 2 * r.T - r.M < 2 -
      (r.Y - (r.M - 1) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact690 {r : Register} (b0 : Outside true r (-1) true 1 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -2 ∨ r.d < r.M -
      r.T + (1 - (r.M - r.T) + 1) - r.X + 2 * (r.M - r.T) := by
  normalize_fact b0 3

private theorem fact691 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact692 {r : Register} (b0 : Outside true r (-1) true 1 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ 0 < r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 5

private theorem fact693 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact694 {r : Register} (b0 : Outside true r (-1) true 1 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n) < -1 ∨ 2 * r.d +
      (2 * r.T - (r.M + r.M)) < r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) - r.Y := by
  normalize_fact b0 4

private theorem fact695 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact696 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact697 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact698 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact699 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact700 {r : Register} (b0 : Outside true r (-1) true 1 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact701 {r : Register} (b0 : Frame true r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact702 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact703 {r : Register} (b0 : Frame true r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact704 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact705 {r : Register} (b0 : Frame true r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact706 {r : Register} (b0 : Frame true r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact707 {r : Register} (b0 : Frame true r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact708 {r : Register} (b0 : Frame true r (-1) true 2) :
    1 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ r.T ∨ r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 1 (-1)

private theorem fact709 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.M +
      (r.X - (r.M - r.T) + r.d) ≤ 2 * r.T ∨ 2 * r.T ≤ r.X - (r.M - r.T) + r.d := by
  normalize_fact gap b0 3 0 2 (-1)

private theorem fact710 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact711 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 1 ∨ r.T + r.T - r.M < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 6

private theorem fact712 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 2 ∨ r.T + r.T - r.M < r.X - (r.M - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact713 {r : Register} (b0 : Outside true r (-1) true 2 3 0) :
    r.Y - (r.M - 1) + (r.d - r.n) < 3 ∨ 3 * (r.T + r.T - r.M) < 2 * (r.X - (r.M - r.T) + r.d) := by
  normalize_fact b0 8

private theorem fact714 {r : Register} (b0 : Outside true r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact715 {r : Register} (b0 : Outside true r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -3 ∨ r.d < r.M -
      r.T + (1 - (r.M - r.T) + 1) - r.X + 3 * (r.M - r.T) := by
  normalize_fact b0 2

private theorem fact716 {r : Register} (b0 : Outside true r (-1) true 2 4 0) :
    r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + (r.d - r.n) < -1 ∨ r.d +
      (r.T - r.M) < r.M - r.T + (1 - (r.M - r.T) + 1) - r.X := by
  normalize_fact b0 4

private theorem fact717 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact718 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact719 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact720 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    0 < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact721 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact722 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact723 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact724 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact725 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact726 {r : Register} (b0 : Outside true r (-1) true 2 4 1) :
    r.M + r.M ≤ 4 + (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact727 {r : Register} (b0 : Outside true r (-1) true 2 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact728 {r : Register} (b0 : Frame true r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact729 {r : Register} (b0 : Frame true r (-1) true 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact730 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact731 {r : Register} (b0 : Frame true r (-1) true 2) :
    r.T + r.T - r.M < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.T) + (r.d + -r.n) < r.T +
      r.T - r.M ∨ r.Y - (r.M - 1) + 2 * r.d ≤ 2 ∨ r.M ≤ r.Y - (r.M - 1) + 2 * r.d - 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact732 {r : Register} (b0 : Outside true r (-1) true 2 4 3) :
    r.M ≤ 4 + (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n)) + r.T := by
  normalize_fact b0 0

private theorem fact733 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact734 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact735 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T ≤ 4 + (r.Y - (r.M - 1)) + r.M := by
  normalize_fact b0 0

private theorem fact736 {r : Register} (b0 : Frame true r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact737 {r : Register} (b0 : Frame true r (-1) true 2) :
    0 < r.X - (r.M - r.T) + r.n ∨ r.X - (r.M - r.T) + r.n < 0 ∨ r.Y - (r.M - 1) + (-r.d - r.n) ≤ 0 ∨
      r.M ≤ r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact738 {r : Register} (b0 : Frame true r (-1) true 2) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ r.Y -
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) < r.M + r.M - 2 * r.T ∨ r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 ≤ 0 ∨ r.M ≤ r.X - (r.M - r.T + (1 - (r.M - r.T) + 1))
      + 1 := by
  normalize_fact gap b0 4 1 0 0

private theorem fact739 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < -1 ∨ r.M - (r.T + r.T) < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 4

private theorem fact740 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.X - (r.M - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact741 {r : Register} (b0 : Outside true r (-1) true 2 3 1) :
    2 * r.T - r.M - (r.Y - (r.M - 1)) < 1 ∨ r.T + r.T - r.M < 2 * (1 - (r.X - (r.M - r.T))) := by
  normalize_fact b0 6

private theorem fact742 {r : Register} (b0 : Outside true r (-1) true 2 4 1) :
    r.M + r.M - 2 * r.T - (r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)))) < 1 ∨ r.M
      - r.T < r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 6

private theorem fact743 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.Y < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact744 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.Y < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X := by
  normalize_fact b0 1 4

private theorem fact745 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.T - r.M < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * r.T - r.M ∨ r.M + (r.X - (r.M - r.T)) ≤
      1 ∨ 1 ≤ r.X - (r.M - r.T) := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact746 {r : Register} (b0 : Outside true r (-1) true 2 4 3) :
    r.M - r.T - (r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + (r.d + -r.n)) < 2 ∨ 2 *
      (r.M + r.M - 2 * r.T) < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) + 2 *
      r.d + 1 := by
  normalize_fact b0 7

private theorem fact747 {r : Register} (b0 : Outside true r (-1) true 2 3 2) :
    r.X - (r.M - r.T) + r.n < 0 ∨ 0 < r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact748 {r : Register} (b0 : Outside true r (-1) true 2 3 2) :
    r.X - (r.M - r.T) + r.n < 1 ∨ 2 * r.T - r.M < r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact749 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact750 {r : Register} (b0 : Outside true r (-1) true 2 3 2) :
    r.X - (r.M - r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact751 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T - r.M < r.X - (r.M - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1) + 2 * r.d < 2 := by
  normalize_fact b0 5

private theorem fact752 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T ≤ 4 + (r.X - (r.M - r.T) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact753 {r : Register} (b0 : Outside true r (-1) true 2 3 3) :
    r.T + r.T - r.M - (r.X - (r.M - r.T) + (r.d + -r.n)) < -1 ∨ r.M - 2 * r.T < 2 -
      (r.Y - (r.M - 1) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact754 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact755 {r : Register} (b0 : Outside true r (-1) true 2 4 1) :
    r.M + r.M - 2 * r.T < r.Y - (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T))) ∨ 0 < r.X -
      (r.M - r.T + (1 - (r.M - r.T) + 1)) + 1 := by
  normalize_fact b0 5

private theorem fact756 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact757 {r : Register} (b0 : Frame true r (-1) true 2) :
    0 < r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n < 0 ∨
      r.Y - 2 * r.T + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - 2 * r.T + (-r.d - r.n) := by
  normalize_fact gap b0 2 2 0 (-1)

private theorem fact758 {r : Register} (b0 : Outside true r (-1) true 2 4 2) :
    r.X - (r.M - r.T + (1 - (r.M - r.T) + 1)) + r.n < 0 ∨ 0 < r.n + r.d +
      (r.M - 1 + (2 * r.T - r.M + 1 - (r.M + r.M - 2 * r.T)) - r.Y) := by
  normalize_fact b0 5

private theorem fact759 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    -1 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact760 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    0 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact761 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact762 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact763 {r : Register} (b0 : Frame true r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact764 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact765 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact766 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.d ≤ -(3 * r.T) := by
  normalize_fact b0 0 2

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 h; have f11 := fact11 h; have f12 := fact12 g; have f13 := fact13 g
  have f14 := fact14 g; have f15 := fact15 z; have f16 := fact16 s; have f17 := fact17 s
  have f18 := fact18 p; have f19 := fact19 p; have f20 := fact20 p; have f21 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact1 h; have f1 := fact7 h; have f2 := fact22 h; have f3 := fact8 h
  have f4 := fact10 h; have f5 := fact12 g; have f6 := fact23 z; have f7 := fact24 s
  have f8 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact22 h
  have f9 := fact8 h; have f10 := fact9 h; have f11 := fact10 h; have f12 := fact11 h
  have f13 := fact12 g; have f14 := fact13 g; have f15 := fact14 g; have f16 := fact25 z
  have f17 := fact26 s; have f18 := fact24 s; have f19 := fact27 s; have f20 := fact28 s
  have f21 := fact29 s; have f22 := fact16 s; have f23 := fact17 s; have f24 := fact18 p
  have f25 := fact19 p; have f26 := fact20 p; have f27 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26 f27
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact31 z; have f6 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact6 h; have f3 := fact7 h; have f4 := fact8 h
  have f5 := fact32 g; have f6 := fact15 z; have f7 := fact33 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact30 h
  have f4 := fact34 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 h; have f9 := fact8 h; have f10 := fact35 h; have f11 := fact36 h
  have f12 := fact37 h; have f13 := fact38 g; have f14 := fact39 g; have f15 := fact40 s
  have f16 := fact41 s; have f17 := fact24 s; have f18 := fact16 s; have f19 := fact42 p
  have f20 := fact33 p; have f21 := fact20 p; have f22 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact5 h; have f4 := fact6 h
  have f5 := fact7 h; have f6 := fact22 h; have f7 := fact8 h; have f8 := fact37 h
  have f9 := fact32 g; have f10 := fact38 g; have f11 := fact39 g; have f12 := fact40 s
  have f13 := fact41 s; have f14 := fact24 s; have f15 := fact33 p; have f16 := fact20 p
  have f17 := fact21 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenLowFace7 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact10 h; have f6 := fact43 h; have f7 := fact44 g
  have f8 := fact45 g; have f9 := fact46 g; have f10 := fact15 z; have f11 := fact47 z
  have f12 := fact16 s; have f13 := fact18 p; have f14 := fact19 p; have f15 := fact33 p
  have f16 := fact20 p; have f17 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenLowFace8 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact34 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact22 h; have f7 := fact45 g
  have f8 := fact23 z; have f9 := fact40 s; have f10 := fact24 s; have f11 := fact16 s
  have f12 := fact20 p; have f13 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenLowFace9 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact34 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact22 h; have f7 := fact8 h
  have f8 := fact43 h; have f9 := fact44 g; have f10 := fact45 g; have f11 := fact46 g
  have f12 := fact40 s; have f13 := fact24 s; have f14 := fact16 s; have f15 := fact19 p
  have f16 := fact20 p; have f17 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenLowFace10 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact1 h; have f1 := fact48 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact30 h; have f5 := fact34 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 h; have f9 := fact8 h; have f10 := fact10 h; have f11 := fact36 h
  have f12 := fact49 g; have f13 := fact15 z; have f14 := fact50 z; have f15 := fact18 p
  have f16 := fact33 p; have f17 := fact20 p; have f18 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenLowFace11 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact30 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 h; have f9 := fact8 h; have f10 := fact10 h; have f11 := fact36 h
  have f12 := fact51 h; have f13 := fact37 h; have f14 := fact52 g; have f15 := fact53 g
  have f16 := fact54 z; have f17 := fact40 s; have f18 := fact41 s; have f19 := fact24 s
  have f20 := fact42 p; have f21 := fact33 p; have f22 := fact20 p; have f23 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directEvenLowFace12 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 1)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact6 h
  have f4 := fact7 h; have f5 := fact22 h; have f6 := fact8 h; have f7 := fact10 h
  have f8 := fact52 g; have f9 := fact53 g; have f10 := fact55 z; have f11 := fact56 s
  have f12 := fact40 s; have f13 := fact41 s; have f14 := fact24 s; have f15 := fact42 p
  have f16 := fact57 p; have f17 := fact18 p; have f18 := fact20 p; have f19 := fact21 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenLowFace13 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact15 z; have f6 := fact58 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace14 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 0)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact2 h; have f1 := fact30 h; have f2 := fact7 h; have f3 := fact22 h
  have f4 := fact8 h; have f5 := fact12 g; have f6 := fact23 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace15 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 0) : False := by
  have f0 := fact2 h; have f1 := fact30 h; have f2 := fact7 h; have f3 := fact22 h
  have f4 := fact8 h; have f5 := fact12 g; have f6 := fact58 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace16 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 0) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact32 g; have f6 := fact15 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace17 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact30 h
  have f4 := fact34 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 h; have f9 := fact8 h; have f10 := fact10 h; have f11 := fact37 h
  have f12 := fact59 h; have f13 := fact32 g; have f14 := fact38 g; have f15 := fact60 g
  have f16 := fact39 g; have f17 := fact61 z; have f18 := fact56 s; have f19 := fact62 s
  have f20 := fact63 s; have f21 := fact40 s; have f22 := fact41 s; have f23 := fact16 s
  have f24 := fact64 s; have f25 := fact58 p; have f26 := fact65 p; have f27 := fact66 p
  have f28 := fact67 p; have f29 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26 f27 f28 f29
  all_goals omega

private theorem directEvenLowFace18 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact34 h
  have f4 := fact6 h; have f5 := fact7 h; have f6 := fact22 h; have f7 := fact8 h
  have f8 := fact10 h; have f9 := fact37 h; have f10 := fact38 g; have f11 := fact39 g
  have f12 := fact25 z; have f13 := fact56 s; have f14 := fact69 s; have f15 := fact62 s
  have f16 := fact63 s; have f17 := fact40 s; have f18 := fact41 s; have f19 := fact16 s
  have f20 := fact58 p; have f21 := fact65 p; have f22 := fact66 p; have f23 := fact70 p
  have f24 := fact67 p; have f25 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem directEvenLowFace19 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 1)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact4 h; have f3 := fact30 h
  have f4 := fact5 h; have f5 := fact6 h; have f6 := fact22 h; have f7 := fact8 h
  have f8 := fact32 g; have f9 := fact31 z; have f10 := fact71 z; have f11 := fact41 s
  have f12 := fact64 s; have f13 := fact58 p; have f14 := fact65 p; have f15 := fact66 p
  have f16 := fact67 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenLowFace20 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 2) : False := by
  have f0 := fact1 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact30 h
  have f4 := fact34 h; have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h
  have f8 := fact22 h; have f9 := fact8 h; have f10 := fact10 h; have f11 := fact44 g
  have f12 := fact45 g; have f13 := fact56 s; have f14 := fact62 s; have f15 := fact63 s
  have f16 := fact40 s; have f17 := fact16 s; have f18 := fact58 p; have f19 := fact70 p
  have f20 := fact67 p; have f21 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenLowFace21 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Outside true r 1 false 0 3 2)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact7 h
  have f4 := fact22 h; have f5 := fact8 h; have f6 := fact44 g; have f7 := fact31 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace22 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 1) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact6 h
  have f4 := fact7 h; have f5 := fact22 h; have f6 := fact8 h; have f7 := fact10 h
  have f8 := fact51 h; have f9 := fact37 h; have f10 := fact52 g; have f11 := fact53 g
  have f12 := fact61 z; have f13 := fact54 z; have f14 := fact56 s; have f15 := fact62 s
  have f16 := fact63 s; have f17 := fact40 s; have f18 := fact41 s; have f19 := fact64 s
  have f20 := fact58 p; have f21 := fact72 p; have f22 := fact65 p; have f23 := fact66 p
  have f24 := fact67 p; have f25 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem directEvenLowFace23 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 2) : False := by
  have f0 := fact2 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact6 h
  have f4 := fact7 h; have f5 := fact22 h; have f6 := fact8 h; have f7 := fact10 h
  have f8 := fact52 g; have f9 := fact53 g; have f10 := fact55 z; have f11 := fact56 s
  have f12 := fact62 s; have f13 := fact63 s; have f14 := fact40 s; have f15 := fact41 s
  have f16 := fact58 p; have f17 := fact72 p; have f18 := fact67 p; have f19 := fact68 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenLowFace24 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (p : Inside true r 1 false 0 2)
    (g : Outside true r 1 false 0 3 3)
    (z : Outside true r 1 false 0 4 3) : False := by
  have f0 := fact1 h; have f1 := fact3 h; have f2 := fact30 h; have f3 := fact5 h
  have f4 := fact6 h; have f5 := fact22 h; have f6 := fact8 h; have f7 := fact52 g
  have f8 := fact31 z; have f9 := fact71 z; have f10 := fact41 s; have f11 := fact64 s
  have f12 := fact58 p; have f13 := fact72 p; have f14 := fact65 p; have f15 := fact66 p
  have f16 := fact67 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame true r 1 false 0) :
    Cover (fun i => (shape true r 1 i).contains r false 0) := by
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
    · exact directEvenLowFace2 h s p g z
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace4 h p g z
    · exact directEvenLowFace5 h s p g
    · exact directEvenLowFace6 h s p g
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace7 h s p g z
    · exact directEvenLowFace8 h s p g z
    · exact directEvenLowFace9 h s p g
    · exact directEvenLowFace3 h p z
    · exact directEvenLowFace10 h p g z
    · exact directEvenLowFace11 h s p g z
    · exact directEvenLowFace12 h s p g z
    · exact directEvenLowFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenLowFace13 h p z
    · exact directEvenLowFace14 h g z
    · exact directEvenLowFace15 h p g
    · exact directEvenLowFace15 h p g
    · exact directEvenLowFace16 h g z
    · exact directEvenLowFace17 h s p g z
    · exact directEvenLowFace18 h s p g z
    · exact directEvenLowFace19 h s p g z
    · exact directEvenLowFace13 h p z
    · exact directEvenLowFace20 h s p g
    · exact directEvenLowFace20 h s p g
    · exact directEvenLowFace21 h g z
    · exact directEvenLowFace13 h p z
    · exact directEvenLowFace22 h s p g z
    · exact directEvenLowFace23 h s p g z
    · exact directEvenLowFace24 h s p g z

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact82 h; have f10 := fact83 h; have f11 := fact84 g
  have f12 := fact85 g; have f13 := fact86 g; have f14 := fact87 z; have f15 := fact88 z
  have f16 := fact89 z; have f17 := fact90 s; have f18 := fact91 s; have f19 := fact92 p
  have f20 := fact93 p; have f21 := fact94 p; have f22 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact79 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact96 h; have f7 := fact97 g
  have f8 := fact98 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 0)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact96 h; have f10 := fact82 h; have f11 := fact83 h
  have f12 := fact97 g; have f13 := fact84 g; have f14 := fact85 g; have f15 := fact86 g
  have f16 := fact99 z; have f17 := fact90 s; have f18 := fact91 s; have f19 := fact92 p
  have f20 := fact94 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 1)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact100 z; have f7 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact101 g; have f7 := fact87 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact76 h; have f3 := fact77 h
  have f4 := fact78 h; have f5 := fact79 h; have f6 := fact80 h; have f7 := fact81 h
  have f8 := fact96 h; have f9 := fact102 h; have f10 := fact103 h; have f11 := fact104 h
  have f12 := fact105 g; have f13 := fact106 g; have f14 := fact107 g; have f15 := fact108 z
  have f16 := fact109 s; have f17 := fact110 s; have f18 := fact90 s; have f19 := fact93 p
  have f20 := fact94 p; have f21 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact79 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact96 h
  have f8 := fact111 h; have f9 := fact104 h; have f10 := fact105 g; have f11 := fact106 g
  have f12 := fact107 g; have f13 := fact112 z; have f14 := fact109 s; have f15 := fact110 s
  have f16 := fact93 p; have f17 := fact94 p; have f18 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact113 h; have f10 := fact114 g; have f11 := fact115 g
  have f12 := fact87 z; have f13 := fact88 z; have f14 := fact90 s; have f15 := fact92 p
  have f16 := fact93 p; have f17 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact79 h; have f6 := fact80 h; have f7 := fact81 h
  have f8 := fact96 h; have f9 := fact114 g; have f10 := fact98 z; have f11 := fact109 s
  have f12 := fact110 s; have f13 := fact90 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact76 h; have f3 := fact77 h
  have f4 := fact78 h; have f5 := fact116 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact96 h; have f10 := fact113 h; have f11 := fact114 g
  have f12 := fact115 g; have f13 := fact99 z; have f14 := fact109 s; have f15 := fact110 s
  have f16 := fact90 s; have f17 := fact92 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact75 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact103 h; have f7 := fact117 g
  have f8 := fact87 z; have f9 := fact89 z; have f10 := fact92 p; have f11 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact96 h; have f10 := fact102 h; have f11 := fact118 h
  have f12 := fact103 h; have f13 := fact104 h; have f14 := fact119 g; have f15 := fact108 z
  have f16 := fact109 s; have f17 := fact110 s; have f18 := fact91 s; have f19 := fact120 p
  have f20 := fact94 p; have f21 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact79 h; have f7 := fact80 h
  have f8 := fact81 h; have f9 := fact96 h; have f10 := fact119 g; have f11 := fact112 z
  have f12 := fact109 s; have f13 := fact110 s; have f14 := fact120 p; have f15 := fact121 p
  have f16 := fact94 p; have f17 := fact95 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (z : Outside true r 1 false 1 4 0) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact87 z; have f7 := fact122 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace14 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 0) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact96 h; have f6 := fact97 g; have f7 := fact122 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace15 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact75 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact104 h; have f6 := fact105 g; have f7 := fact106 g
  have f8 := fact123 z; have f9 := fact108 z; have f10 := fact109 s; have f11 := fact124 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenMiddleFace16 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact80 h; have f7 := fact81 h
  have f8 := fact96 h; have f9 := fact111 h; have f10 := fact104 h; have f11 := fact105 g
  have f12 := fact106 g; have f13 := fact107 g; have f14 := fact99 z; have f15 := fact112 z
  have f16 := fact109 s; have f17 := fact90 s; have f18 := fact125 p; have f19 := fact126 p
  have f20 := fact127 p; have f21 := fact124 p; have f22 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directEvenMiddleFace17 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 1)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact76 h; have f3 := fact77 h
  have f4 := fact79 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact101 g
  have f8 := fact100 z; have f9 := fact129 z; have f10 := fact130 s; have f11 := fact131 s
  have f12 := fact126 p; have f13 := fact127 p; have f14 := fact124 p; have f15 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenMiddleFace18 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact96 h
  have f8 := fact132 g; have f9 := fact114 g; have f10 := fact109 s; have f11 := fact90 s
  have f12 := fact126 p; have f13 := fact127 p; have f14 := fact133 p; have f15 := fact124 p
  have f16 := fact128 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenMiddleFace19 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Outside true r 1 false 1 3 2)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact73 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact96 h; have f7 := fact132 g
  have f8 := fact100 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace20 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 1) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact96 h
  have f8 := fact118 h; have f9 := fact104 h; have f10 := fact134 g; have f11 := fact119 g
  have f12 := fact123 z; have f13 := fact108 z; have f14 := fact109 s; have f15 := fact135 p
  have f16 := fact125 p; have f17 := fact126 p; have f18 := fact127 p; have f19 := fact124 p
  have f20 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenMiddleFace21 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (g : Outside true r 1 false 1 3 3)
    (z : Outside true r 1 false 1 4 2) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact76 h
  have f4 := fact77 h; have f5 := fact78 h; have f6 := fact80 h; have f7 := fact81 h
  have f8 := fact96 h; have f9 := fact119 g; have f10 := fact99 z; have f11 := fact112 z
  have f12 := fact109 s; have f13 := fact135 p; have f14 := fact125 p; have f15 := fact126 p
  have f16 := fact127 p; have f17 := fact124 p; have f18 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace22 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2)
    (z : Outside true r 1 false 1 4 3) : False := by
  have f0 := fact73 h; have f1 := fact74 h; have f2 := fact76 h; have f3 := fact77 h
  have f4 := fact79 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact100 z
  have f8 := fact129 z; have f9 := fact130 s; have f10 := fact126 p; have f11 := fact127 p
  have f12 := fact124 p; have f13 := fact128 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame true r 1 false 1) :
    Cover (fun i => (shape true r 1 i).contains r false 1) := by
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
    · exact directEvenMiddleFace8 h s g z
    · exact directEvenMiddleFace9 h s p g z
    · exact directEvenMiddleFace3 h p z
    · exact directEvenMiddleFace10 h p g z
    · exact directEvenMiddleFace11 h s p g z
    · exact directEvenMiddleFace12 h s p g z
    · exact directEvenMiddleFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace14 h p g
    · exact directEvenMiddleFace4 h g z
    · exact directEvenMiddleFace15 h s p g z
    · exact directEvenMiddleFace16 h s p g z
    · exact directEvenMiddleFace17 h s p g z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace18 h s p g
    · exact directEvenMiddleFace18 h s p g
    · exact directEvenMiddleFace19 h g z
    · exact directEvenMiddleFace13 h p z
    · exact directEvenMiddleFace20 h s p g z
    · exact directEvenMiddleFace21 h s p g z
    · exact directEvenMiddleFace22 h s p z

private theorem directEvenHighFace0 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact140 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact145 h; have f10 := fact146 h; have f11 := fact147 h
  have f12 := fact148 g; have f13 := fact149 g; have f14 := fact150 g; have f15 := fact151 z
  have f16 := fact152 s; have f17 := fact153 s; have f18 := fact154 s; have f19 := fact155 p
  have f20 := fact156 p; have f21 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact148 g; have f6 := fact158 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 0)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact160 h; have f3 := fact137 h
  have f4 := fact138 h; have f5 := fact139 h; have f6 := fact141 h; have f7 := fact142 h
  have f8 := fact143 h; have f9 := fact144 h; have f10 := fact145 h; have f11 := fact146 h
  have f12 := fact147 h; have f13 := fact148 g; have f14 := fact161 g; have f15 := fact149 g
  have f16 := fact150 g; have f17 := fact162 z; have f18 := fact163 s; have f19 := fact152 s
  have f20 := fact164 s; have f21 := fact165 s; have f22 := fact166 s; have f23 := fact153 s
  have f24 := fact154 s; have f25 := fact155 p; have f26 := fact156 p; have f27 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26 f27
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact167 z; have f6 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact168 g; have f6 := fact151 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact137 h; have f3 := fact138 h
  have f4 := fact139 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact169 h; have f10 := fact170 h; have f11 := fact171 h
  have f12 := fact172 g; have f13 := fact173 g; have f14 := fact174 g; have f15 := fact175 z
  have f16 := fact176 s; have f17 := fact152 s; have f18 := fact153 s; have f19 := fact177 p
  have f20 := fact156 p; have f21 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact137 h; have f3 := fact138 h
  have f4 := fact139 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact178 h; have f10 := fact171 h; have f11 := fact172 g
  have f12 := fact173 g; have f13 := fact174 g; have f14 := fact179 z; have f15 := fact176 s
  have f16 := fact152 s; have f17 := fact180 p; have f18 := fact177 p; have f19 := fact156 p
  have f20 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact139 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact143 h; have f6 := fact144 h; have f7 := fact181 h
  have f8 := fact182 g; have f9 := fact183 g; have f10 := fact151 z; have f11 := fact184 z
  have f12 := fact153 s; have f13 := fact155 p; have f14 := fact177 p; have f15 := fact156 p
  have f16 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenHighFace8 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact137 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact142 h; have f6 := fact143 h; have f7 := fact144 h
  have f8 := fact182 g; have f9 := fact158 z; have f10 := fact176 s; have f11 := fact152 s
  have f12 := fact153 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHighFace9 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact143 h; have f6 := fact144 h; have f7 := fact181 h
  have f8 := fact185 g; have f9 := fact182 g; have f10 := fact183 g; have f11 := fact162 z
  have f12 := fact176 s; have f13 := fact152 s; have f14 := fact153 s; have f15 := fact186 p
  have f16 := fact155 p; have f17 := fact156 p; have f18 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenHighFace10 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact137 h; have f3 := fact138 h
  have f4 := fact139 h; have f5 := fact140 h; have f6 := fact141 h; have f7 := fact142 h
  have f8 := fact144 h; have f9 := fact170 h; have f10 := fact187 g; have f11 := fact151 z
  have f12 := fact188 z; have f13 := fact155 p; have f14 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenHighFace11 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact160 h; have f3 := fact137 h
  have f4 := fact138 h; have f5 := fact139 h; have f6 := fact140 h; have f7 := fact141 h
  have f8 := fact142 h; have f9 := fact143 h; have f10 := fact144 h; have f11 := fact170 h
  have f12 := fact171 h; have f13 := fact189 g; have f14 := fact175 z; have f15 := fact176 s
  have f16 := fact152 s; have f17 := fact180 p; have f18 := fact177 p; have f19 := fact156 p
  have f20 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directEvenHighFace12 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact136 h; have f1 := fact160 h; have f2 := fact137 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact142 h; have f6 := fact143 h; have f7 := fact144 h
  have f8 := fact187 g; have f9 := fact189 g; have f10 := fact162 z; have f11 := fact176 s
  have f12 := fact152 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHighFace13 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (z : Outside true r 1 false 2 4 0) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact151 z; have f6 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace14 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 0) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact143 h; have f5 := fact148 g; have f6 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace15 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact139 h; have f1 := fact141 h; have f2 := fact144 h; have f3 := fact171 h
  have f4 := fact172 g; have f5 := fact173 g; have f6 := fact191 z; have f7 := fact175 z
  have f8 := fact176 s; have f9 := fact192 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directEvenHighFace16 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact137 h; have f3 := fact138 h
  have f4 := fact139 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact178 h; have f10 := fact171 h; have f11 := fact172 g
  have f12 := fact173 g; have f13 := fact174 g; have f14 := fact162 z; have f15 := fact179 z
  have f16 := fact176 s; have f17 := fact153 s; have f18 := fact192 p; have f19 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directEvenHighFace17 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 1)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact139 h; have f1 := fact141 h; have f2 := fact144 h; have f3 := fact168 g
  have f4 := fact194 z; have f5 := fact195 s; have f6 := fact190 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace18 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact139 h; have f3 := fact141 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact185 g; have f7 := fact182 g
  have f8 := fact176 s; have f9 := fact153 s; have f10 := fact196 p; have f11 := fact197 p
  have f12 := fact192 p; have f13 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenHighFace19 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Outside true r 1 false 2 3 2)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact138 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact143 h; have f6 := fact185 g; have f7 := fact167 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenHighFace20 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 1) : False := by
  have f0 := fact136 h; have f1 := fact137 h; have f2 := fact139 h; have f3 := fact141 h
  have f4 := fact142 h; have f5 := fact143 h; have f6 := fact144 h; have f7 := fact171 h
  have f8 := fact198 g; have f9 := fact189 g; have f10 := fact158 z; have f11 := fact191 z
  have f12 := fact175 z; have f13 := fact176 s; have f14 := fact195 s; have f15 := fact196 p
  have f16 := fact192 p; have f17 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directEvenHighFace21 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2)
    (g : Outside true r 1 false 2 3 3)
    (z : Outside true r 1 false 2 4 2) : False := by
  have f0 := fact159 h; have f1 := fact136 h; have f2 := fact160 h; have f3 := fact137 h
  have f4 := fact139 h; have f5 := fact141 h; have f6 := fact142 h; have f7 := fact143 h
  have f8 := fact144 h; have f9 := fact145 h; have f10 := fact189 g; have f11 := fact162 z
  have f12 := fact176 s; have f13 := fact199 p; have f14 := fact192 p; have f15 := fact193 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directEvenHighFace22 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 2)
    (z : Outside true r 1 false 2 4 3) : False := by
  have f0 := fact159 h; have f1 := fact139 h; have f2 := fact141 h; have f3 := fact144 h
  have f4 := fact194 z; have f5 := fact196 p; have f6 := fact193 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame true r 1 false 2) :
    Cover (fun i => (shape true r 1 i).contains r false 2) := by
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
    · exact directEvenHighFace8 h s g z
    · exact directEvenHighFace9 h s p g z
    · exact directEvenHighFace3 h p z
    · exact directEvenHighFace10 h p g z
    · exact directEvenHighFace11 h s p g z
    · exact directEvenHighFace12 h s g z
    · exact directEvenHighFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directEvenHighFace13 h p z
    · exact directEvenHighFace1 h g z
    · exact directEvenHighFace14 h p g
    · exact directEvenHighFace14 h p g
    · exact directEvenHighFace4 h g z
    · exact directEvenHighFace15 h s p g z
    · exact directEvenHighFace16 h s p g z
    · exact directEvenHighFace17 h s p g z
    · exact directEvenHighFace13 h p z
    · exact directEvenHighFace18 h s p g
    · exact directEvenHighFace18 h s p g
    · exact directEvenHighFace19 h g z
    · exact directEvenHighFace13 h p z
    · exact directEvenHighFace20 h s p g z
    · exact directEvenHighFace21 h s p g z
    · exact directEvenHighFace22 h p z

private theorem directOddLowFace0 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact204 h; have f5 := fact205 h; have f6 := fact206 g; have f7 := fact207 g
  have f8 := fact208 z; have f9 := fact209 s; have f10 := fact210 s; have f11 := fact211 s
  have f12 := fact212 p; have f13 := fact213 p; have f14 := fact214 p; have f15 := fact215 p
  have f16 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 0)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact200 h; have f1 := fact202 h; have f2 := fact203 h; have f3 := fact217 h
  have f4 := fact204 h; have f5 := fact218 g; have f6 := fact219 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 0) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact217 h; have f5 := fact204 h; have f6 := fact205 h; have f7 := fact218 g
  have f8 := fact206 g; have f9 := fact207 g; have f10 := fact220 s; have f11 := fact209 s
  have f12 := fact210 s; have f13 := fact211 s; have f14 := fact213 p; have f15 := fact214 p
  have f16 := fact215 p; have f17 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 1)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact204 h; have f5 := fact221 z; have f6 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact204 h; have f5 := fact222 g; have f6 := fact208 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact223 h; have f3 := fact202 h
  have f4 := fact224 h; have f5 := fact203 h; have f6 := fact217 h; have f7 := fact204 h
  have f8 := fact225 h; have f9 := fact226 h; have f10 := fact227 g; have f11 := fact228 g
  have f12 := fact229 s; have f13 := fact230 s; have f14 := fact231 s; have f15 := fact232 s
  have f16 := fact220 s; have f17 := fact212 p; have f18 := fact233 p; have f19 := fact215 p
  have f20 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact234 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact224 h
  have f4 := fact203 h; have f5 := fact217 h; have f6 := fact204 h; have f7 := fact226 h
  have f8 := fact227 g; have f9 := fact228 g; have f10 := fact235 z; have f11 := fact229 s
  have f12 := fact230 s; have f13 := fact231 s; have f14 := fact232 s; have f15 := fact220 s
  have f16 := fact212 p; have f17 := fact233 p; have f18 := fact215 p; have f19 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact223 h; have f3 := fact202 h
  have f4 := fact224 h; have f5 := fact203 h; have f6 := fact204 h; have f7 := fact236 g
  have f8 := fact237 g; have f9 := fact208 z; have f10 := fact209 s; have f11 := fact210 s
  have f12 := fact212 p; have f13 := fact213 p; have f14 := fact214 p; have f15 := fact215 p
  have f16 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact201 h; have f1 := fact223 h; have f2 := fact202 h; have f3 := fact224 h
  have f4 := fact217 h; have f5 := fact204 h; have f6 := fact238 g; have f7 := fact219 z
  have f8 := fact229 s; have f9 := fact230 s; have f10 := fact231 s; have f11 := fact220 s
  have f12 := fact209 s; have f13 := fact239 s; have f14 := fact240 s; have f15 := fact212 p
  have f16 := fact215 p; have f17 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddLowFace9 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact234 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact224 h
  have f4 := fact203 h; have f5 := fact217 h; have f6 := fact204 h; have f7 := fact236 g
  have f8 := fact238 g; have f9 := fact237 g; have f10 := fact241 z; have f11 := fact229 s
  have f12 := fact230 s; have f13 := fact231 s; have f14 := fact220 s; have f15 := fact209 s
  have f16 := fact239 s; have f17 := fact240 s; have f18 := fact210 s; have f19 := fact212 p
  have f20 := fact214 p; have f21 := fact215 p; have f22 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem directOddLowFace10 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact242 h; have f1 := fact223 h; have f2 := fact243 h; have f3 := fact224 h
  have f4 := fact204 h; have f5 := fact225 h; have f6 := fact244 g; have f7 := fact245 g
  have f8 := fact208 z; have f9 := fact233 p; have f10 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLowFace11 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact242 h; have f1 := fact234 h; have f2 := fact200 h; have f3 := fact201 h
  have f4 := fact223 h; have f5 := fact202 h; have f6 := fact243 h; have f7 := fact224 h
  have f8 := fact203 h; have f9 := fact217 h; have f10 := fact204 h; have f11 := fact225 h
  have f12 := fact246 g; have f13 := fact245 g; have f14 := fact219 z; have f15 := fact247 z
  have f16 := fact232 s; have f17 := fact233 p; have f18 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace12 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact234 h; have f1 := fact200 h; have f2 := fact201 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact248 h; have f6 := fact203 h; have f7 := fact204 h
  have f8 := fact249 h; have f9 := fact246 g; have f10 := fact245 g; have f11 := fact241 z
  have f12 := fact250 s; have f13 := fact220 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddLowFace13 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (z : Outside true r 1 true 0 4 0) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact204 h; have f5 := fact208 z; have f6 := fact251 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace14 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 0) : False := by
  have f0 := fact200 h; have f1 := fact202 h; have f2 := fact203 h; have f3 := fact217 h
  have f4 := fact204 h; have f5 := fact218 g; have f6 := fact251 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace15 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact242 h; have f1 := fact200 h; have f2 := fact201 h; have f3 := fact202 h
  have f4 := fact243 h; have f5 := fact203 h; have f6 := fact217 h; have f7 := fact204 h
  have f8 := fact252 h; have f9 := fact226 h; have f10 := fact253 h; have f11 := fact222 g
  have f12 := fact227 g; have f13 := fact254 g; have f14 := fact228 g; have f15 := fact219 z
  have f16 := fact255 z; have f17 := fact231 s; have f18 := fact232 s; have f19 := fact256 p
  have f20 := fact257 p; have f21 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddLowFace16 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact234 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact243 h
  have f4 := fact224 h; have f5 := fact217 h; have f6 := fact204 h; have f7 := fact226 h
  have f8 := fact222 g; have f9 := fact227 g; have f10 := fact228 g; have f11 := fact241 z
  have f12 := fact231 s; have f13 := fact232 s; have f14 := fact251 p; have f15 := fact256 p
  have f16 := fact257 p; have f17 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddLowFace17 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 1)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact242 h; have f1 := fact200 h; have f2 := fact201 h; have f3 := fact202 h
  have f4 := fact243 h; have f5 := fact203 h; have f6 := fact217 h; have f7 := fact204 h
  have f8 := fact252 h; have f9 := fact222 g; have f10 := fact221 z; have f11 := fact259 z
  have f12 := fact232 s; have f13 := fact257 p; have f14 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddLowFace18 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact223 h; have f1 := fact224 h; have f2 := fact204 h; have f3 := fact238 g
  have f4 := fact219 z; have f5 := fact257 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace19 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact201 h; have f1 := fact202 h; have f2 := fact204 h; have f3 := fact238 g
  have f4 := fact241 z; have f5 := fact231 s; have f6 := fact260 p; have f7 := fact257 p
  have f8 := fact258 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace20 {r : Register}
    (h : Frame true r 1 true 0)
    (g : Outside true r 1 true 0 3 2)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact200 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact203 h
  have f4 := fact217 h; have f5 := fact204 h; have f6 := fact236 g; have f7 := fact221 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddLowFace21 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 1) : False := by
  have f0 := fact242 h; have f1 := fact201 h; have f2 := fact202 h; have f3 := fact243 h
  have f4 := fact217 h; have f5 := fact204 h; have f6 := fact261 h; have f7 := fact226 h
  have f8 := fact246 g; have f9 := fact245 g; have f10 := fact255 z; have f11 := fact247 z
  have f12 := fact262 s; have f13 := fact232 s; have f14 := fact251 p; have f15 := fact257 p
  have f16 := fact258 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddLowFace22 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 2) : False := by
  have f0 := fact234 h; have f1 := fact200 h; have f2 := fact201 h; have f3 := fact202 h
  have f4 := fact248 h; have f5 := fact203 h; have f6 := fact217 h; have f7 := fact204 h
  have f8 := fact246 g; have f9 := fact245 g; have f10 := fact241 z; have f11 := fact232 s
  have f12 := fact263 p; have f13 := fact257 p; have f14 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddLowFace23 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2)
    (g : Outside true r 1 true 0 3 3)
    (z : Outside true r 1 true 0 4 3) : False := by
  have f0 := fact201 h; have f1 := fact202 h; have f2 := fact217 h; have f3 := fact204 h
  have f4 := fact252 h; have f5 := fact246 g; have f6 := fact259 z; have f7 := fact262 s
  have f8 := fact232 s; have f9 := fact263 p; have f10 := fact264 p; have f11 := fact265 p
  have f12 := fact257 p; have f13 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame true r 1 true 0) :
    Cover (fun i => (shape true r 1 i).contains r true 0) := by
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
    · exact directOddLowFace8 h s p g z
    · exact directOddLowFace9 h s p g z
    · exact directOddLowFace3 h p z
    · exact directOddLowFace10 h p g z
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
    · exact directOddLowFace18 h p g z
    · exact directOddLowFace19 h s p g z
    · exact directOddLowFace20 h g z
    · exact directOddLowFace13 h p z
    · exact directOddLowFace21 h s p g z
    · exact directOddLowFace22 h s p g z
    · exact directOddLowFace23 h s p g z

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact266 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact273 h
  have f8 := fact274 h; have f9 := fact275 g; have f10 := fact276 g; have f11 := fact277 z
  have f12 := fact278 s; have f13 := fact279 p; have f14 := fact280 p; have f15 := fact281 p
  have f16 := fact282 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 0)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact271 h
  have f4 := fact272 h; have f5 := fact284 h; have f6 := fact285 g; have f7 := fact286 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 0) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact284 h
  have f8 := fact273 h; have f9 := fact274 h; have f10 := fact285 g; have f11 := fact275 g
  have f12 := fact276 g; have f13 := fact278 s; have f14 := fact279 p; have f15 := fact280 p
  have f16 := fact281 p; have f17 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 1)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact287 z; have f7 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact288 g; have f7 := fact277 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 h; have f6 := fact271 h; have f7 := fact272 h
  have f8 := fact284 h; have f9 := fact289 h; have f10 := fact290 h; have f11 := fact291 g
  have f12 := fact292 g; have f13 := fact293 s; have f14 := fact294 s; have f15 := fact295 s
  have f16 := fact296 p; have f17 := fact281 p; have f18 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 h; have f6 := fact271 h; have f7 := fact272 h
  have f8 := fact290 h; have f9 := fact291 g; have f10 := fact292 g; have f11 := fact297 z
  have f12 := fact293 s; have f13 := fact294 s; have f14 := fact295 s; have f15 := fact296 p
  have f16 := fact281 p; have f17 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddMiddleFace7 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact266 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact273 h
  have f8 := fact298 g; have f9 := fact299 g; have f10 := fact277 z; have f11 := fact278 s
  have f12 := fact279 p; have f13 := fact280 p; have f14 := fact281 p; have f15 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace8 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact300 g
  have f8 := fact286 z; have f9 := fact293 s; have f10 := fact295 s; have f11 := fact301 s
  have f12 := fact302 s; have f13 := fact303 s; have f14 := fact281 p; have f15 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace9 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 2) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact284 h
  have f8 := fact298 g; have f9 := fact300 g; have f10 := fact299 g; have f11 := fact293 s
  have f12 := fact295 s; have f13 := fact301 s; have f14 := fact302 s; have f15 := fact303 s
  have f16 := fact278 s; have f17 := fact280 p; have f18 := fact281 p; have f19 := fact282 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace10 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact289 h
  have f8 := fact304 g; have f9 := fact305 g; have f10 := fact277 z; have f11 := fact296 p
  have f12 := fact282 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddMiddleFace11 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 h; have f6 := fact271 h; have f7 := fact272 h
  have f8 := fact284 h; have f9 := fact273 h; have f10 := fact289 h; have f11 := fact306 g
  have f12 := fact305 g; have f13 := fact307 z; have f14 := fact294 s; have f15 := fact296 p
  have f16 := fact282 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddMiddleFace12 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact266 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact284 h; have f7 := fact306 g
  have f8 := fact305 g; have f9 := fact297 z; have f10 := fact308 s; have f11 := fact294 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddMiddleFace13 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (z : Outside true r 1 true 1 4 0) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact277 z; have f7 := fact309 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace14 {r : Register}
    (h : Frame true r 1 true 1)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 0) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact271 h
  have f4 := fact272 h; have f5 := fact284 h; have f6 := fact285 g; have f7 := fact309 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace15 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 h; have f6 := fact271 h; have f7 := fact272 h
  have f8 := fact284 h; have f9 := fact310 h; have f10 := fact290 h; have f11 := fact311 h
  have f12 := fact288 g; have f13 := fact291 g; have f14 := fact312 g; have f15 := fact292 g
  have f16 := fact286 z; have f17 := fact313 z; have f18 := fact308 s; have f19 := fact293 s
  have f20 := fact294 s; have f21 := fact309 p; have f22 := fact314 p; have f23 := fact315 p
  have f24 := fact316 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem directOddMiddleFace16 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact290 h
  have f8 := fact291 g; have f9 := fact292 g; have f10 := fact317 z; have f11 := fact293 s
  have f12 := fact294 s; have f13 := fact318 p; have f14 := fact315 p; have f15 := fact316 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace17 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 1)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact283 h; have f1 := fact266 h; have f2 := fact267 h; have f3 := fact268 h
  have f4 := fact269 h; have f5 := fact270 h; have f6 := fact271 h; have f7 := fact272 h
  have f8 := fact284 h; have f9 := fact310 h; have f10 := fact288 g; have f11 := fact287 z
  have f12 := fact319 z; have f13 := fact294 s; have f14 := fact309 p; have f15 := fact315 p
  have f16 := fact316 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddMiddleFace18 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact270 h; have f5 := fact271 h; have f6 := fact272 h; have f7 := fact284 h
  have f8 := fact298 g; have f9 := fact300 g; have f10 := fact286 z; have f11 := fact293 s
  have f12 := fact318 p; have f13 := fact314 p; have f14 := fact315 p; have f15 := fact316 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace19 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact267 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact271 h
  have f4 := fact300 g; have f5 := fact317 z; have f6 := fact293 s; have f7 := fact318 p
  have f8 := fact315 p; have f9 := fact316 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddMiddleFace20 {r : Register}
    (h : Frame true r 1 true 1)
    (g : Outside true r 1 true 1 3 2)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact283 h; have f1 := fact267 h; have f2 := fact268 h; have f3 := fact269 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact284 h; have f7 := fact298 g
  have f8 := fact287 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddMiddleFace21 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 1) : False := by
  have f0 := fact267 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact271 h
  have f4 := fact284 h; have f5 := fact320 h; have f6 := fact290 h; have f7 := fact306 g
  have f8 := fact305 g; have f9 := fact313 z; have f10 := fact307 z; have f11 := fact321 s
  have f12 := fact294 s; have f13 := fact322 p; have f14 := fact315 p; have f15 := fact316 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace22 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 2) : False := by
  have f0 := fact267 h; have f1 := fact268 h; have f2 := fact269 h; have f3 := fact270 h
  have f4 := fact271 h; have f5 := fact272 h; have f6 := fact284 h; have f7 := fact306 g
  have f8 := fact305 g; have f9 := fact317 z; have f10 := fact297 z; have f11 := fact294 s
  have f12 := fact322 p; have f13 := fact318 p; have f14 := fact315 p; have f15 := fact316 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddMiddleFace23 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2)
    (g : Outside true r 1 true 1 3 3)
    (z : Outside true r 1 true 1 4 3) : False := by
  have f0 := fact267 h; have f1 := fact269 h; have f2 := fact270 h; have f3 := fact271 h
  have f4 := fact284 h; have f5 := fact273 h; have f6 := fact310 h; have f7 := fact306 g
  have f8 := fact319 z; have f9 := fact294 s; have f10 := fact322 p; have f11 := fact315 p
  have f12 := fact316 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame true r 1 true 1) :
    Cover (fun i => (shape true r 1 i).contains r true 1) := by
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
    · exact directOddMiddleFace8 h s p g z
    · exact directOddMiddleFace9 h s p g
    · exact directOddMiddleFace3 h p z
    · exact directOddMiddleFace10 h p g z
    · exact directOddMiddleFace11 h s p g z
    · exact directOddMiddleFace12 h s g z
    · exact directOddMiddleFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace1 h g z
    · exact directOddMiddleFace14 h p g
    · exact directOddMiddleFace14 h p g
    · exact directOddMiddleFace4 h g z
    · exact directOddMiddleFace15 h s p g z
    · exact directOddMiddleFace16 h s p g z
    · exact directOddMiddleFace17 h s p g z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace18 h s p g z
    · exact directOddMiddleFace19 h s p g z
    · exact directOddMiddleFace20 h g z
    · exact directOddMiddleFace13 h p z
    · exact directOddMiddleFace21 h s p g z
    · exact directOddMiddleFace22 h s p g z
    · exact directOddMiddleFace23 h s p g z

private theorem directOddHighFace0 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact330 h
  have f8 := fact331 h; have f9 := fact332 g; have f10 := fact333 g; have f11 := fact334 z
  have f12 := fact335 s; have f13 := fact336 s; have f14 := fact337 p; have f15 := fact338 p
  have f16 := fact339 p; have f17 := fact340 p; have f18 := fact341 p; have f19 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact343 h; have f5 := fact344 g; have f6 := fact345 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 0)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact330 h; have f7 := fact331 h
  have f8 := fact344 g; have f9 := fact332 g; have f10 := fact333 g; have f11 := fact346 z
  have f12 := fact347 s; have f13 := fact335 s; have f14 := fact336 s; have f15 := fact338 p
  have f16 := fact339 p; have f17 := fact341 p; have f18 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 1)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact348 z; have f6 := fact342 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact349 g; have f6 := fact334 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact350 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact351 h; have f9 := fact352 h; have f10 := fact353 h; have f11 := fact354 g
  have f12 := fact355 g; have f13 := fact345 z; have f14 := fact356 s; have f15 := fact357 s
  have f16 := fact347 s; have f17 := fact337 p; have f18 := fact340 p; have f19 := fact341 p
  have f20 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact324 h; have f1 := fact326 h; have f2 := fact350 h; have f3 := fact358 h
  have f4 := fact328 h; have f5 := fact343 h; have f6 := fact351 h; have f7 := fact353 h
  have f8 := fact354 g; have f9 := fact355 g; have f10 := fact346 z; have f11 := fact359 z
  have f12 := fact356 s; have f13 := fact357 s; have f14 := fact347 s; have f15 := fact340 p
  have f16 := fact341 p; have f17 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact330 h; have f9 := fact360 h; have f10 := fact361 h; have f11 := fact362 g
  have f12 := fact363 g; have f13 := fact364 g; have f14 := fact334 z; have f15 := fact365 z
  have f16 := fact335 s; have f17 := fact336 s; have f18 := fact337 p; have f19 := fact338 p
  have f20 := fact339 p; have f21 := fact340 p; have f22 := fact341 p; have f23 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directOddHighFace8 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact327 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact343 h; have f7 := fact363 g
  have f8 := fact345 z; have f9 := fact356 s; have f10 := fact347 s; have f11 := fact336 s
  have f12 := fact341 p; have f13 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directOddHighFace9 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 2) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact326 h; have f3 := fact327 h
  have f4 := fact328 h; have f5 := fact366 h; have f6 := fact343 h; have f7 := fact361 h
  have f8 := fact362 g; have f9 := fact363 g; have f10 := fact364 g; have f11 := fact356 s
  have f12 := fact347 s; have f13 := fact336 s; have f14 := fact339 p; have f15 := fact341 p
  have f16 := fact342 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace10 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact352 h; have f9 := fact367 g; have f10 := fact334 z; have f11 := fact368 z
  have f12 := fact337 p; have f13 := fact338 p; have f14 := fact340 p; have f15 := fact341 p
  have f16 := fact342 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace11 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact350 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact351 h; have f9 := fact352 h; have f10 := fact369 h; have f11 := fact353 h
  have f12 := fact370 g; have f13 := fact371 g; have f14 := fact372 z; have f15 := fact373 s
  have f16 := fact357 s; have f17 := fact347 s; have f18 := fact337 p; have f19 := fact340 p
  have f20 := fact341 p; have f21 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddHighFace12 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact366 h; have f5 := fact329 h; have f6 := fact343 h; have f7 := fact370 g
  have f8 := fact371 g; have f9 := fact359 z; have f10 := fact374 s; have f11 := fact357 s
  have f12 := fact347 s; have f13 := fact338 p; have f14 := fact341 p; have f15 := fact342 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace13 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (z : Outside true r 1 true 2 4 0) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact334 z; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace14 {r : Register}
    (h : Frame true r 1 true 2)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 0) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact343 h; have f5 := fact344 g; have f6 := fact375 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace15 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact350 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact351 h; have f9 := fact330 h; have f10 := fact353 h; have f11 := fact376 h
  have f12 := fact349 g; have f13 := fact354 g; have f14 := fact377 g; have f15 := fact355 g
  have f16 := fact345 z; have f17 := fact378 z; have f18 := fact356 s; have f19 := fact357 s
  have f20 := fact379 s; have f21 := fact380 p; have f22 := fact381 p; have f23 := fact382 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directOddHighFace16 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact366 h; have f7 := fact329 h
  have f8 := fact343 h; have f9 := fact353 h; have f10 := fact349 g; have f11 := fact354 g
  have f12 := fact355 g; have f13 := fact346 z; have f14 := fact356 s; have f15 := fact357 s
  have f16 := fact336 s; have f17 := fact383 p; have f18 := fact380 p; have f19 := fact381 p
  have f20 := fact382 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem directOddHighFace17 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (g : Outside true r 1 true 2 3 1)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact350 h; have f1 := fact328 h; have f2 := fact351 h; have f3 := fact349 g
  have f4 := fact384 z; have f5 := fact379 s; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace18 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact362 g; have f9 := fact363 g; have f10 := fact345 z; have f11 := fact356 s
  have f12 := fact336 s; have f13 := fact383 p; have f14 := fact380 p; have f15 := fact381 p
  have f16 := fact382 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace19 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 2) : False := by
  have f0 := fact323 h; have f1 := fact324 h; have f2 := fact325 h; have f3 := fact326 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact362 g; have f9 := fact363 g; have f10 := fact356 s; have f11 := fact336 s
  have f12 := fact375 p; have f13 := fact383 p; have f14 := fact380 p; have f15 := fact381 p
  have f16 := fact382 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directOddHighFace20 {r : Register}
    (h : Frame true r 1 true 2)
    (g : Outside true r 1 true 2 3 2)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact343 h; have f6 := fact362 g; have f7 := fact348 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace21 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 1) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact350 h
  have f4 := fact328 h; have f5 := fact366 h; have f6 := fact329 h; have f7 := fact343 h
  have f8 := fact351 h; have f9 := fact369 h; have f10 := fact353 h; have f11 := fact370 g
  have f12 := fact371 g; have f13 := fact345 z; have f14 := fact378 z; have f15 := fact372 z
  have f16 := fact357 s; have f17 := fact379 s; have f18 := fact385 p; have f19 := fact386 p
  have f20 := fact381 p; have f21 := fact382 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem directOddHighFace22 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 2) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact328 h
  have f4 := fact366 h; have f5 := fact329 h; have f6 := fact343 h; have f7 := fact370 g
  have f8 := fact371 g; have f9 := fact346 z; have f10 := fact359 z; have f11 := fact357 s
  have f12 := fact386 p; have f13 := fact383 p; have f14 := fact381 p; have f15 := fact382 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem directOddHighFace23 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2)
    (g : Outside true r 1 true 2 3 3)
    (z : Outside true r 1 true 2 4 3) : False := by
  have f0 := fact324 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact350 h
  have f4 := fact327 h; have f5 := fact328 h; have f6 := fact366 h; have f7 := fact329 h
  have f8 := fact343 h; have f9 := fact351 h; have f10 := fact370 g; have f11 := fact384 z
  have f12 := fact357 s; have f13 := fact379 s; have f14 := fact375 p; have f15 := fact387 p
  have f16 := fact385 p; have f17 := fact386 p; have f18 := fact381 p; have f19 := fact382 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame true r 1 true 2) :
    Cover (fun i => (shape true r 1 i).contains r true 2) := by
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
    · exact directOddHighFace0 h s p g z
    · exact directOddHighFace1 h g z
    · exact directOddHighFace2 h s p g z
    · exact directOddHighFace3 h p z
    · exact directOddHighFace4 h g z
    · exact directOddHighFace5 h s p g z
    · exact directOddHighFace6 h s p g z
    · exact directOddHighFace3 h p z
    · exact directOddHighFace7 h s p g z
    · exact directOddHighFace8 h s p g z
    · exact directOddHighFace9 h s p g
    · exact directOddHighFace3 h p z
    · exact directOddHighFace10 h p g z
    · exact directOddHighFace11 h s p g z
    · exact directOddHighFace12 h s p g z
    · exact directOddHighFace3 h p z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact directOddHighFace13 h p z
    · exact directOddHighFace1 h g z
    · exact directOddHighFace14 h p g
    · exact directOddHighFace14 h p g
    · exact directOddHighFace4 h g z
    · exact directOddHighFace15 h s p g z
    · exact directOddHighFace16 h s p g z
    · exact directOddHighFace17 h s g z
    · exact directOddHighFace13 h p z
    · exact directOddHighFace18 h s p g z
    · exact directOddHighFace19 h s p g
    · exact directOddHighFace20 h g z
    · exact directOddHighFace13 h p z
    · exact directOddHighFace21 h s p g z
    · exact directOddHighFace22 h s p g z
    · exact directOddHighFace23 h s p g z

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact390 h; have f3 := fact391 h
  have f4 := fact392 h; have f5 := fact393 h; have f6 := fact394 h; have f7 := fact395 h
  have f8 := fact396 h; have f9 := fact397 h; have f10 := fact398 g; have f11 := fact399 g
  have f12 := fact400 g; have f13 := fact401 g; have f14 := fact402 z; have f15 := fact403 z
  have f16 := fact404 z; have f17 := fact405 s; have f18 := fact406 p; have f19 := fact407 p
  have f20 := fact408 p; have f21 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact410 h; have f1 := fact391 h; have f2 := fact394 h; have f3 := fact398 g
  have f4 := fact411 z; have f5 := fact412 s; have f6 := fact408 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 1)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact395 h; have f5 := fact414 z; have f6 := fact408 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 0) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact390 h; have f3 := fact413 h
  have f4 := fact391 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact394 h
  have f8 := fact395 h; have f9 := fact415 h; have f10 := fact396 h; have f11 := fact397 h
  have f12 := fact416 h; have f13 := fact398 g; have f14 := fact399 g; have f15 := fact400 g
  have f16 := fact401 g; have f17 := fact412 s; have f18 := fact417 s; have f19 := fact418 s
  have f20 := fact419 s; have f21 := fact405 s; have f22 := fact406 p; have f23 := fact407 p
  have f24 := fact408 p; have f25 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact395 h; have f5 := fact420 g; have f6 := fact402 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact410 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact413 h
  have f4 := fact391 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact394 h
  have f8 := fact395 h; have f9 := fact421 h; have f10 := fact422 h; have f11 := fact423 g
  have f12 := fact424 g; have f13 := fact425 g; have f14 := fact426 z; have f15 := fact427 s
  have f16 := fact412 s; have f17 := fact407 p; have f18 := fact408 p; have f19 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact410 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact390 h
  have f4 := fact413 h; have f5 := fact391 h; have f6 := fact392 h; have f7 := fact393 h
  have f8 := fact394 h; have f9 := fact395 h; have f10 := fact415 h; have f11 := fact428 h
  have f12 := fact429 h; have f13 := fact422 h; have f14 := fact423 g; have f15 := fact424 g
  have f16 := fact425 g; have f17 := fact430 z; have f18 := fact431 s; have f19 := fact427 s
  have f20 := fact412 s; have f21 := fact418 s; have f22 := fact419 s; have f23 := fact432 p
  have f24 := fact407 p; have f25 := fact408 p; have f26 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact410 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact390 h
  have f4 := fact413 h; have f5 := fact391 h; have f6 := fact393 h; have f7 := fact395 h
  have f8 := fact421 h; have f9 := fact433 g; have f10 := fact434 g; have f11 := fact402 z
  have f12 := fact404 z; have f13 := fact407 p; have f14 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact435 h; have f1 := fact410 h; have f2 := fact388 h; have f3 := fact413 h
  have f4 := fact436 h; have f5 := fact391 h; have f6 := fact393 h; have f7 := fact394 h
  have f8 := fact395 h; have f9 := fact421 h; have f10 := fact434 g; have f11 := fact426 z
  have f12 := fact427 s; have f13 := fact412 s; have f14 := fact407 p; have f15 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact395 h; have f5 := fact434 g; have f6 := fact430 z; have f7 := fact437 s
  have f8 := fact427 s; have f9 := fact412 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact410 h; have f1 := fact389 h; have f2 := fact390 h; have f3 := fact413 h
  have f4 := fact391 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact395 h
  have f8 := fact438 g; have f9 := fact402 z; have f10 := fact405 s; have f11 := fact406 p
  have f12 := fact407 p; have f13 := fact408 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact410 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact413 h
  have f4 := fact392 h; have f5 := fact393 h; have f6 := fact394 h; have f7 := fact395 h
  have f8 := fact415 h; have f9 := fact439 g; have f10 := fact411 z; have f11 := fact431 s
  have f12 := fact427 s; have f13 := fact412 s; have f14 := fact418 s; have f15 := fact419 s
  have f16 := fact432 p; have f17 := fact407 p; have f18 := fact408 p; have f19 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 1)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact394 h; have f5 := fact395 h; have f6 := fact415 h; have f7 := fact440 g
  have f8 := fact439 g; have f9 := fact438 g; have f10 := fact441 z; have f11 := fact431 s
  have f12 := fact427 s; have f13 := fact412 s; have f14 := fact418 s; have f15 := fact419 s
  have f16 := fact405 s; have f17 := fact432 p; have f18 := fact442 p; have f19 := fact443 p
  have f20 := fact406 p; have f21 := fact407 p; have f22 := fact408 p; have f23 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (z : Outside true r (-1) false 0 4 0) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact395 h; have f5 := fact402 z; have f6 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 0)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact388 h; have f1 := fact413 h; have f2 := fact393 h; have f3 := fact394 h
  have f4 := fact395 h; have f5 := fact398 g; have f6 := fact411 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 0) : False := by
  have f0 := fact388 h; have f1 := fact413 h; have f2 := fact393 h; have f3 := fact394 h
  have f4 := fact395 h; have f5 := fact398 g; have f6 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact435 h; have f1 := fact436 h; have f2 := fact422 h; have f3 := fact423 g
  have f4 := fact424 g; have f5 := fact445 z; have f6 := fact426 z; have f7 := fact427 s
  have f8 := fact446 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact410 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact390 h
  have f4 := fact413 h; have f5 := fact436 h; have f6 := fact391 h; have f7 := fact392 h
  have f8 := fact393 h; have f9 := fact394 h; have f10 := fact395 h; have f11 := fact447 h
  have f12 := fact420 g; have f13 := fact414 z; have f14 := fact448 z; have f15 := fact449 s
  have f16 := fact450 p; have f17 := fact451 p; have f18 := fact452 p; have f19 := fact453 p
  have f20 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseEvenLowFace18 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 1)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact435 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact413 h
  have f4 := fact436 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact394 h
  have f8 := fact395 h; have f9 := fact429 h; have f10 := fact422 h; have f11 := fact423 g
  have f12 := fact424 g; have f13 := fact425 g; have f14 := fact441 z; have f15 := fact430 z
  have f16 := fact427 s; have f17 := fact450 p; have f18 := fact454 p; have f19 := fact451 p
  have f20 := fact453 p; have f21 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenLowFace19 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 1) : False := by
  have f0 := fact435 h; have f1 := fact390 h; have f2 := fact413 h; have f3 := fact436 h
  have f4 := fact391 h; have f5 := fact395 h; have f6 := fact422 h; have f7 := fact434 g
  have f8 := fact445 z; have f9 := fact426 z; have f10 := fact427 s; have f11 := fact451 p
  have f12 := fact453 p; have f13 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace20 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact390 h; have f3 := fact413 h
  have f4 := fact436 h; have f5 := fact391 h; have f6 := fact392 h; have f7 := fact393 h
  have f8 := fact394 h; have f9 := fact395 h; have f10 := fact447 h; have f11 := fact455 g
  have f12 := fact414 z; have f13 := fact448 z; have f14 := fact449 s; have f15 := fact450 p
  have f16 := fact451 p; have f17 := fact453 p; have f18 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseEvenLowFace21 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 2)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact435 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact413 h
  have f4 := fact436 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact395 h
  have f8 := fact434 g; have f9 := fact441 z; have f10 := fact430 z; have f11 := fact427 s
  have f12 := fact450 p; have f13 := fact453 p; have f14 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace22 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 3) : False := by
  have f0 := fact435 h; have f1 := fact388 h; have f2 := fact413 h; have f3 := fact436 h
  have f4 := fact392 h; have f5 := fact393 h; have f6 := fact395 h; have f7 := fact440 g
  have f8 := fact439 g; have f9 := fact427 s; have f10 := fact454 p; have f11 := fact456 p
  have f12 := fact453 p; have f13 := fact446 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenLowFace23 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 2) : False := by
  have f0 := fact388 h; have f1 := fact389 h; have f2 := fact413 h; have f3 := fact393 h
  have f4 := fact394 h; have f5 := fact395 h; have f6 := fact440 g; have f7 := fact414 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace24 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (p : Inside true r (-1) false 0 2)
    (g : Outside true r (-1) false 0 3 3)
    (z : Outside true r (-1) false 0 4 3) : False := by
  have f0 := fact435 h; have f1 := fact388 h; have f2 := fact389 h; have f3 := fact413 h
  have f4 := fact436 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact395 h
  have f8 := fact440 g; have f9 := fact439 g; have f10 := fact441 z; have f11 := fact427 s
  have f12 := fact450 p; have f13 := fact451 p; have f14 := fact456 p; have f15 := fact453 p
  have f16 := fact446 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame true r (-1) false 0) :
    Cover (fun i => (shape true r (-1) i).contains r false 0) := by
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
    · exact reverseEvenLowFace7 h p g z
    · exact reverseEvenLowFace8 h s p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace9 h s g z
    · exact reverseEvenLowFace10 h s p g z
    · exact reverseEvenLowFace11 h s p g z
    · exact reverseEvenLowFace2 h p z
    · exact reverseEvenLowFace12 h s p g z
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
    · exact reverseEvenLowFace22 h s p g
    · exact reverseEvenLowFace23 h g z
    · exact reverseEvenLowFace24 h s p g z

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact464 h
  have f8 := fact465 h; have f9 := fact466 g; have f10 := fact467 g; have f11 := fact468 z
  have f12 := fact469 s; have f13 := fact470 p; have f14 := fact471 p; have f15 := fact472 p
  have f16 := fact473 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 0)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact462 h
  have f4 := fact463 h; have f5 := fact474 h; have f6 := fact475 g; have f7 := fact476 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 1)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact477 z; have f7 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 0) : False := by
  have f0 := fact458 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact478 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact474 h
  have f8 := fact464 h; have f9 := fact465 h; have f10 := fact475 g; have f11 := fact466 g
  have f12 := fact467 g; have f13 := fact469 s; have f14 := fact470 p; have f15 := fact471 p
  have f16 := fact472 p; have f17 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact479 g; have f7 := fact468 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact458 h; have f3 := fact459 h
  have f4 := fact460 h; have f5 := fact461 h; have f6 := fact478 h; have f7 := fact462 h
  have f8 := fact463 h; have f9 := fact474 h; have f10 := fact464 h; have f11 := fact481 h
  have f12 := fact482 h; have f13 := fact483 g; have f14 := fact484 g; have f15 := fact485 s
  have f16 := fact486 s; have f17 := fact487 s; have f18 := fact488 s; have f19 := fact489 s
  have f20 := fact490 s; have f21 := fact491 s; have f22 := fact492 p; have f23 := fact493 p
  have f24 := fact472 p; have f25 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact458 h; have f3 := fact459 h
  have f4 := fact460 h; have f5 := fact461 h; have f6 := fact478 h; have f7 := fact462 h
  have f8 := fact463 h; have f9 := fact474 h; have f10 := fact482 h; have f11 := fact483 g
  have f12 := fact484 g; have f13 := fact494 z; have f14 := fact485 s; have f15 := fact486 s
  have f16 := fact487 s; have f17 := fact488 s; have f18 := fact492 p; have f19 := fact493 p
  have f20 := fact472 p; have f21 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact458 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact481 h; have f7 := fact495 g
  have f8 := fact496 g; have f9 := fact468 z; have f10 := fact497 s; have f11 := fact472 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact458 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact474 h; have f7 := fact464 h
  have f8 := fact481 h; have f9 := fact498 g; have f10 := fact496 g; have f11 := fact476 z
  have f12 := fact499 z; have f13 := fact497 s; have f14 := fact487 s; have f15 := fact493 p
  have f16 := fact472 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact480 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact474 h
  have f8 := fact498 g; have f9 := fact496 g; have f10 := fact500 z; have f11 := fact494 z
  have f12 := fact497 s; have f13 := fact487 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact458 h; have f3 := fact459 h
  have f4 := fact460 h; have f5 := fact461 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact464 h; have f9 := fact501 g; have f10 := fact502 g; have f11 := fact468 z
  have f12 := fact469 s; have f13 := fact470 p; have f14 := fact471 p; have f15 := fact472 p
  have f16 := fact473 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact478 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact474 h; have f9 := fact464 h; have f10 := fact503 g; have f11 := fact502 g
  have f12 := fact476 z; have f13 := fact485 s; have f14 := fact486 s; have f15 := fact488 s
  have f16 := fact489 s; have f17 := fact490 s; have f18 := fact491 s; have f19 := fact469 s
  have f20 := fact492 p; have f21 := fact472 p; have f22 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (g : Outside true r (-1) false 1 3 3) : False := by
  have f0 := fact457 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact478 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact474 h; have f9 := fact464 h; have f10 := fact501 g; have f11 := fact503 g
  have f12 := fact502 g; have f13 := fact485 s; have f14 := fact486 s; have f15 := fact488 s
  have f16 := fact489 s; have f17 := fact490 s; have f18 := fact491 s; have f19 := fact469 s
  have f20 := fact492 p; have f21 := fact471 p; have f22 := fact472 p; have f23 := fact473 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseEvenMiddleFace13 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (z : Outside true r (-1) false 1 4 0) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact468 z; have f7 := fact504 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace14 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 0) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact462 h
  have f4 := fact463 h; have f5 := fact474 h; have f6 := fact475 g; have f7 := fact504 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace15 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact480 h; have f1 := fact460 h; have f2 := fact461 h; have f3 := fact462 h
  have f4 := fact463 h; have f5 := fact474 h; have f6 := fact464 h; have f7 := fact482 h
  have f8 := fact483 g; have f9 := fact505 g; have f10 := fact484 g; have f11 := fact506 z
  have f12 := fact486 s; have f13 := fact487 s; have f14 := fact507 p; have f15 := fact508 p
  have f16 := fact509 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace16 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact458 h; have f3 := fact459 h
  have f4 := fact460 h; have f5 := fact461 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact474 h; have f9 := fact464 h; have f10 := fact510 h; have f11 := fact511 h
  have f12 := fact482 h; have f13 := fact477 z; have f14 := fact512 z; have f15 := fact487 s
  have f16 := fact504 p; have f17 := fact513 p; have f18 := fact507 p; have f19 := fact514 p
  have f20 := fact508 p; have f21 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseEvenMiddleFace17 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 1)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact478 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact482 h; have f9 := fact483 g; have f10 := fact484 g; have f11 := fact515 z
  have f12 := fact486 s; have f13 := fact487 s; have f14 := fact516 p; have f15 := fact508 p
  have f16 := fact509 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace18 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 1) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact458 h; have f3 := fact459 h
  have f4 := fact460 h; have f5 := fact461 h; have f6 := fact462 h; have f7 := fact463 h
  have f8 := fact474 h; have f9 := fact517 h; have f10 := fact482 h; have f11 := fact498 g
  have f12 := fact496 g; have f13 := fact506 z; have f14 := fact499 z; have f15 := fact487 s
  have f16 := fact507 p; have f17 := fact514 p; have f18 := fact508 p; have f19 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenMiddleFace19 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact480 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact474 h
  have f8 := fact511 h; have f9 := fact482 h; have f10 := fact498 g; have f11 := fact512 z
  have f12 := fact487 s; have f13 := fact513 p; have f14 := fact507 p; have f15 := fact508 p
  have f16 := fact509 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenMiddleFace20 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 2)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact480 h; have f1 := fact458 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact474 h
  have f8 := fact498 g; have f9 := fact496 g; have f10 := fact515 z; have f11 := fact494 z
  have f12 := fact487 s; have f13 := fact507 p; have f14 := fact516 p; have f15 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenMiddleFace21 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 3) : False := by
  have f0 := fact458 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact474 h; have f7 := fact464 h
  have f8 := fact501 g; have f9 := fact503 g; have f10 := fact486 s; have f11 := fact516 p
  have f12 := fact508 p; have f13 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenMiddleFace22 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 2) : False := by
  have f0 := fact457 h; have f1 := fact459 h; have f2 := fact460 h; have f3 := fact461 h
  have f4 := fact462 h; have f5 := fact463 h; have f6 := fact474 h; have f7 := fact501 g
  have f8 := fact477 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenMiddleFace23 {r : Register}
    (h : Frame true r (-1) false 1)
    (p : Inside true r (-1) false 1 2)
    (g : Outside true r (-1) false 1 3 3)
    (z : Outside true r (-1) false 1 4 3) : False := by
  have f0 := fact457 h; have f1 := fact480 h; have f2 := fact459 h; have f3 := fact460 h
  have f4 := fact461 h; have f5 := fact462 h; have f6 := fact463 h; have f7 := fact503 g
  have f8 := fact515 z; have f9 := fact516 p; have f10 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame true r (-1) false 1) :
    Cover (fun i => (shape true r (-1) i).contains r false 1) := by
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
    · exact reverseEvenMiddleFace1 h g z
    · exact reverseEvenMiddleFace14 h p g
    · exact reverseEvenMiddleFace14 h p g
    · exact reverseEvenMiddleFace4 h g z
    · exact reverseEvenMiddleFace15 h s p g z
    · exact reverseEvenMiddleFace16 h s p z
    · exact reverseEvenMiddleFace17 h s p g z
    · exact reverseEvenMiddleFace13 h p z
    · exact reverseEvenMiddleFace18 h s p g z
    · exact reverseEvenMiddleFace19 h s p g z
    · exact reverseEvenMiddleFace20 h s p g z
    · exact reverseEvenMiddleFace13 h p z
    · exact reverseEvenMiddleFace21 h s p g
    · exact reverseEvenMiddleFace22 h g z
    · exact reverseEvenMiddleFace23 h p g z

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact523 h; have f6 := fact524 h; have f7 := fact525 h
  have f8 := fact526 h; have f9 := fact527 g; have f10 := fact528 g; have f11 := fact529 z
  have f12 := fact530 s; have f13 := fact531 p; have f14 := fact532 p; have f15 := fact533 p
  have f16 := fact534 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 0)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact523 h; have f3 := fact524 h
  have f4 := fact535 h; have f5 := fact536 g; have f6 := fact537 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 1)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact538 z; have f6 := fact533 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact535 h; have f7 := fact525 h
  have f8 := fact526 h; have f9 := fact536 g; have f10 := fact527 g; have f11 := fact528 g
  have f12 := fact530 s; have f13 := fact531 p; have f14 := fact532 p; have f15 := fact533 p
  have f16 := fact534 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact539 g; have f6 := fact529 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact535 h; have f7 := fact525 h
  have f8 := fact540 h; have f9 := fact541 h; have f10 := fact542 g; have f11 := fact543 g
  have f12 := fact544 s; have f13 := fact545 s; have f14 := fact546 s; have f15 := fact547 s
  have f16 := fact548 s; have f17 := fact549 s; have f18 := fact550 s; have f19 := fact551 p
  have f20 := fact552 p; have f21 := fact533 p; have f22 := fact534 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact518 h; have f1 := fact520 h; have f2 := fact521 h; have f3 := fact523 h
  have f4 := fact535 h; have f5 := fact525 h; have f6 := fact541 h; have f7 := fact542 g
  have f8 := fact543 g; have f9 := fact553 z; have f10 := fact544 s; have f11 := fact545 s
  have f12 := fact546 s; have f13 := fact547 s; have f14 := fact551 p; have f15 := fact552 p
  have f16 := fact533 p; have f17 := fact534 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact540 h; have f6 := fact554 g; have f7 := fact555 g
  have f8 := fact529 z; have f9 := fact556 z; have f10 := fact552 p; have f11 := fact533 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact520 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact535 h; have f7 := fact540 h
  have f8 := fact558 g; have f9 := fact555 g; have f10 := fact537 z; have f11 := fact559 z
  have f12 := fact547 s; have f13 := fact552 p; have f14 := fact533 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact535 h; have f6 := fact558 g; have f7 := fact555 g
  have f8 := fact553 z; have f9 := fact547 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact520 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact560 g; have f7 := fact561 g
  have f8 := fact529 z; have f9 := fact530 s; have f10 := fact531 p; have f11 := fact532 p
  have f12 := fact533 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact535 h; have f6 := fact560 g; have f7 := fact562 g
  have f8 := fact537 z; have f9 := fact544 s; have f10 := fact545 s; have f11 := fact546 s
  have f12 := fact548 s; have f13 := fact549 s; have f14 := fact550 s; have f15 := fact551 p
  have f16 := fact533 p; have f17 := fact534 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact535 h; have f6 := fact560 g; have f7 := fact562 g
  have f8 := fact561 g; have f9 := fact553 z; have f10 := fact544 s; have f11 := fact545 s
  have f12 := fact546 s; have f13 := fact548 s; have f14 := fact549 s; have f15 := fact550 s
  have f16 := fact530 s; have f17 := fact551 p; have f18 := fact532 p; have f19 := fact533 p
  have f20 := fact534 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (z : Outside true r (-1) false 2 4 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact529 z; have f6 := fact563 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact523 h; have f3 := fact524 h
  have f4 := fact535 h; have f5 := fact536 g; have f6 := fact563 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact518 h; have f1 := fact520 h; have f2 := fact521 h; have f3 := fact523 h
  have f4 := fact535 h; have f5 := fact525 h; have f6 := fact541 h; have f7 := fact542 g
  have f8 := fact564 g; have f9 := fact543 g; have f10 := fact565 z; have f11 := fact546 s
  have f12 := fact547 s; have f13 := fact566 p; have f14 := fact567 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact535 h; have f5 := fact568 h; have f6 := fact569 h; have f7 := fact538 z
  have f8 := fact570 z; have f9 := fact571 s; have f10 := fact572 s; have f11 := fact546 s
  have f12 := fact547 s; have f13 := fact563 p; have f14 := fact573 p; have f15 := fact566 p
  have f16 := fact567 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseEvenHighFace17 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 1)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact525 h; have f7 := fact541 h
  have f8 := fact542 g; have f9 := fact543 g; have f10 := fact553 z; have f11 := fact546 s
  have f12 := fact547 s; have f13 := fact574 p; have f14 := fact566 p; have f15 := fact567 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenHighFace18 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact520 h
  have f4 := fact521 h; have f5 := fact523 h; have f6 := fact524 h; have f7 := fact535 h
  have f8 := fact525 h; have f9 := fact575 h; have f10 := fact541 h; have f11 := fact558 g
  have f12 := fact555 g; have f13 := fact565 z; have f14 := fact559 z; have f15 := fact547 s
  have f16 := fact563 p; have f17 := fact573 p; have f18 := fact566 p; have f19 := fact567 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseEvenHighFace19 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 2)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact535 h; have f5 := fact569 h; have f6 := fact558 g; have f7 := fact538 z
  have f8 := fact570 z; have f9 := fact546 s; have f10 := fact547 s; have f11 := fact563 p
  have f12 := fact576 p; have f13 := fact577 p; have f14 := fact578 p; have f15 := fact573 p
  have f16 := fact566 p; have f17 := fact567 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseEvenHighFace20 {r : Register}
    (h : Frame true r (-1) false 2)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 1) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact523 h; have f3 := fact524 h
  have f4 := fact562 g; have f5 := fact537 z; have f6 := fact567 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace21 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 2) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact523 h
  have f4 := fact524 h; have f5 := fact535 h; have f6 := fact560 g; have f7 := fact538 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHighFace22 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2)
    (g : Outside true r (-1) false 2 3 3)
    (z : Outside true r (-1) false 2 4 3) : False := by
  have f0 := fact557 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact520 h
  have f4 := fact523 h; have f5 := fact524 h; have f6 := fact562 g; have f7 := fact553 z
  have f8 := fact546 s; have f9 := fact577 p; have f10 := fact578 p; have f11 := fact574 p
  have f12 := fact566 p; have f13 := fact567 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame true r (-1) false 2) :
    Cover (fun i => (shape true r (-1) i).contains r false 2) := by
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
    · exact reverseEvenHighFace0 h s p g z
    · exact reverseEvenHighFace1 h g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace3 h s p g
    · exact reverseEvenHighFace4 h g z
    · exact reverseEvenHighFace5 h s p g
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace6 h s p g z
    · exact reverseEvenHighFace7 h p g z
    · exact reverseEvenHighFace8 h s p g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace9 h s g z
    · exact reverseEvenHighFace10 h s p g z
    · exact reverseEvenHighFace11 h s p g z
    · exact reverseEvenHighFace2 h p z
    · exact reverseEvenHighFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseEvenHighFace13 h p z
    · exact reverseEvenHighFace1 h g z
    · exact reverseEvenHighFace14 h p g
    · exact reverseEvenHighFace14 h p g
    · exact reverseEvenHighFace4 h g z
    · exact reverseEvenHighFace15 h s p g z
    · exact reverseEvenHighFace16 h s p z
    · exact reverseEvenHighFace17 h s p g z
    · exact reverseEvenHighFace13 h p z
    · exact reverseEvenHighFace18 h s p g z
    · exact reverseEvenHighFace19 h s p g z
    · exact reverseEvenHighFace9 h s g z
    · exact reverseEvenHighFace13 h p z
    · exact reverseEvenHighFace20 h p g z
    · exact reverseEvenHighFace21 h g z
    · exact reverseEvenHighFace22 h s p g z

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact579 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact583 h; have f5 := fact584 h; have f6 := fact585 h; have f7 := fact586 h
  have f8 := fact587 g; have f9 := fact588 g; have f10 := fact589 g; have f11 := fact590 g
  have f12 := fact591 z; have f13 := fact592 s; have f14 := fact593 s; have f15 := fact594 s
  have f16 := fact595 s; have f17 := fact596 p; have f18 := fact597 p; have f19 := fact598 p
  have f20 := fact599 p; have f21 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact601 h; have f1 := fact581 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact583 h; have f5 := fact587 g; have f6 := fact604 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 1)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact601 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact602 h
  have f4 := fact583 h; have f5 := fact605 z; have f6 := fact599 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 0)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact579 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact603 h; have f5 := fact583 h; have f6 := fact584 h; have f7 := fact585 h
  have f8 := fact586 h; have f9 := fact587 g; have f10 := fact588 g; have f11 := fact589 g
  have f12 := fact590 g; have f13 := fact606 z; have f14 := fact592 s; have f15 := fact593 s
  have f16 := fact594 s; have f17 := fact607 s; have f18 := fact595 s; have f19 := fact597 p
  have f20 := fact599 p; have f21 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact601 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact602 h
  have f4 := fact583 h; have f5 := fact608 g; have f6 := fact591 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact579 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact603 h; have f5 := fact583 h; have f6 := fact609 h; have f7 := fact610 g
  have f8 := fact604 z; have f9 := fact611 z; have f10 := fact612 s; have f11 := fact613 s
  have f12 := fact592 s; have f13 := fact595 s; have f14 := fact598 p; have f15 := fact599 p
  have f16 := fact600 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact579 h; have f1 := fact614 h; have f2 := fact580 h; have f3 := fact615 h
  have f4 := fact581 h; have f5 := fact582 h; have f6 := fact616 h; have f7 := fact603 h
  have f8 := fact583 h; have f9 := fact617 h; have f10 := fact609 h; have f11 := fact618 g
  have f12 := fact610 g; have f13 := fact619 g; have f14 := fact620 z; have f15 := fact612 s
  have f16 := fact613 s; have f17 := fact592 s; have f18 := fact595 s; have f19 := fact598 p
  have f20 := fact599 p; have f21 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact579 h; have f1 := fact601 h; have f2 := fact580 h; have f3 := fact581 h
  have f4 := fact582 h; have f5 := fact602 h; have f6 := fact583 h; have f7 := fact621 h
  have f8 := fact622 g; have f9 := fact591 z; have f10 := fact623 z; have f11 := fact597 p
  have f12 := fact599 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact579 h; have f1 := fact601 h; have f2 := fact580 h; have f3 := fact615 h
  have f4 := fact581 h; have f5 := fact616 h; have f6 := fact602 h; have f7 := fact603 h
  have f8 := fact583 h; have f9 := fact609 h; have f10 := fact624 g; have f11 := fact625 g
  have f12 := fact611 z; have f13 := fact626 s; have f14 := fact613 s; have f15 := fact596 p
  have f16 := fact598 p; have f17 := fact599 p; have f18 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact614 h; have f1 := fact601 h; have f2 := fact581 h; have f3 := fact627 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact583 h; have f7 := fact628 h
  have f8 := fact624 g; have f9 := fact622 g; have f10 := fact625 g; have f11 := fact606 z
  have f12 := fact620 z; have f13 := fact613 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddLowFace10 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact579 h; have f1 := fact614 h; have f2 := fact580 h; have f3 := fact581 h
  have f4 := fact582 h; have f5 := fact627 h; have f6 := fact602 h; have f7 := fact583 h
  have f8 := fact628 h; have f9 := fact629 h; have f10 := fact630 g; have f11 := fact631 g
  have f12 := fact591 z; have f13 := fact632 z; have f14 := fact595 s; have f15 := fact597 p
  have f16 := fact598 p; have f17 := fact599 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddLowFace11 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact579 h; have f1 := fact601 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact583 h; have f7 := fact630 g
  have f8 := fact604 z; have f9 := fact612 s; have f10 := fact592 s; have f11 := fact595 s
  have f12 := fact599 p; have f13 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddLowFace12 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (g : Outside true r (-1) true 0 3 3) : False := by
  have f0 := fact579 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact603 h; have f5 := fact583 h; have f6 := fact629 h; have f7 := fact630 g
  have f8 := fact631 g; have f9 := fact612 s; have f10 := fact592 s; have f11 := fact595 s
  have f12 := fact597 p; have f13 := fact599 p; have f14 := fact600 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddLowFace13 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (z : Outside true r (-1) true 0 4 0) : False := by
  have f0 := fact601 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact602 h
  have f4 := fact583 h; have f5 := fact591 z; have f6 := fact633 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace14 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 0) : False := by
  have f0 := fact601 h; have f1 := fact581 h; have f2 := fact602 h; have f3 := fact603 h
  have f4 := fact583 h; have f5 := fact587 g; have f6 := fact633 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace15 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact582 h; have f1 := fact609 h; have f2 := fact618 g; have f3 := fact610 g
  have f4 := fact634 z; have f5 := fact611 z; have f6 := fact613 s; have f7 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace16 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact615 h; have f1 := fact616 h; have f2 := fact583 h; have f3 := fact608 g
  have f4 := fact636 z; have f5 := fact637 s; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace17 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 1)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact580 h; have f1 := fact581 h; have f2 := fact582 h; have f3 := fact603 h
  have f4 := fact583 h; have f5 := fact584 h; have f6 := fact617 h; have f7 := fact609 h
  have f8 := fact618 g; have f9 := fact610 g; have f10 := fact619 g; have f11 := fact606 z
  have f12 := fact620 z; have f13 := fact613 s; have f14 := fact638 p; have f15 := fact639 p
  have f16 := fact640 p; have f17 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddLowFace18 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact579 h; have f1 := fact615 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact616 h; have f5 := fact603 h; have f6 := fact583 h; have f7 := fact628 h
  have f8 := fact609 h; have f9 := fact625 g; have f10 := fact604 z; have f11 := fact634 z
  have f12 := fact611 z; have f13 := fact613 s; have f14 := fact637 s; have f15 := fact633 p
  have f16 := fact635 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace19 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact615 h; have f1 := fact581 h; have f2 := fact582 h; have f3 := fact616 h
  have f4 := fact583 h; have f5 := fact636 z; have f6 := fact613 s; have f7 := fact637 s
  have f8 := fact633 p; have f9 := fact638 p; have f10 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddLowFace20 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 2)
    (z : Outside true r (-1) true 0 4 3) : False := by
  have f0 := fact614 h; have f1 := fact601 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact583 h; have f7 := fact584 h
  have f8 := fact628 h; have f9 := fact624 g; have f10 := fact625 g; have f11 := fact606 z
  have f12 := fact620 z; have f13 := fact613 s; have f14 := fact633 p; have f15 := fact641 p
  have f16 := fact638 p; have f17 := fact640 p; have f18 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddLowFace21 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 1) : False := by
  have f0 := fact579 h; have f1 := fact601 h; have f2 := fact581 h; have f3 := fact582 h
  have f4 := fact602 h; have f5 := fact603 h; have f6 := fact583 h; have f7 := fact630 g
  have f8 := fact604 z; have f9 := fact613 s; have f10 := fact595 s; have f11 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddLowFace22 {r : Register}
    (h : Frame true r (-1) true 0)
    (g : Outside true r (-1) true 0 3 3)
    (z : Outside true r (-1) true 0 4 2) : False := by
  have f0 := fact601 h; have f1 := fact580 h; have f2 := fact581 h; have f3 := fact602 h
  have f4 := fact603 h; have f5 := fact583 h; have f6 := fact642 g; have f7 := fact605 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace23 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2)
    (g : Outside true r (-1) true 0 3 3) : False := by
  have f0 := fact579 h; have f1 := fact581 h; have f2 := fact582 h; have f3 := fact603 h
  have f4 := fact583 h; have f5 := fact630 g; have f6 := fact613 s; have f7 := fact595 s
  have f8 := fact638 p; have f9 := fact640 p; have f10 := fact635 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame true r (-1) true 0) :
    Cover (fun i => (shape true r (-1) i).contains r true 0) := by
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
    · exact reverseOddLowFace7 h p g z
    · exact reverseOddLowFace8 h s p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace9 h s g z
    · exact reverseOddLowFace10 h s p g z
    · exact reverseOddLowFace11 h s p g z
    · exact reverseOddLowFace2 h p z
    · exact reverseOddLowFace12 h s p g
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace1 h g z
    · exact reverseOddLowFace14 h p g
    · exact reverseOddLowFace14 h p g
    · exact reverseOddLowFace4 h g z
    · exact reverseOddLowFace15 h s p g z
    · exact reverseOddLowFace16 h s g z
    · exact reverseOddLowFace17 h s p g z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace18 h s p g z
    · exact reverseOddLowFace19 h s p z
    · exact reverseOddLowFace20 h s p g z
    · exact reverseOddLowFace13 h p z
    · exact reverseOddLowFace21 h s p g z
    · exact reverseOddLowFace22 h g z
    · exact reverseOddLowFace23 h s p g

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact651 h; have f9 := fact652 h; have f10 := fact653 g; have f11 := fact654 g
  have f12 := fact655 g; have f13 := fact656 g; have f14 := fact657 z; have f15 := fact658 z
  have f16 := fact659 z; have f17 := fact660 s; have f18 := fact661 s; have f19 := fact662 s
  have f20 := fact663 p; have f21 := fact664 p; have f22 := fact665 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 0)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact649 h
  have f4 := fact650 h; have f5 := fact666 h; have f6 := fact653 g; have f7 := fact667 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 1)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact647 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact668 z; have f7 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 0) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact651 h; have f10 := fact652 h; have f11 := fact654 g
  have f12 := fact655 g; have f13 := fact656 g; have f14 := fact660 s; have f15 := fact662 s
  have f16 := fact663 p; have f17 := fact664 p; have f18 := fact665 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact647 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact669 g; have f7 := fact657 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact670 h; have f10 := fact671 h; have f11 := fact672 h
  have f12 := fact673 g; have f13 := fact674 g; have f14 := fact675 g; have f15 := fact676 z
  have f16 := fact677 s; have f17 := fact678 s; have f18 := fact679 s; have f19 := fact662 s
  have f20 := fact680 p; have f21 := fact664 p; have f22 := fact665 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact681 h; have f10 := fact672 h; have f11 := fact673 g
  have f12 := fact674 g; have f13 := fact675 g; have f14 := fact682 z; have f15 := fact683 z
  have f16 := fact677 s; have f17 := fact678 s; have f18 := fact679 s; have f19 := fact662 s
  have f20 := fact680 p; have f21 := fact664 p; have f22 := fact665 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact671 h; have f9 := fact684 g; have f10 := fact657 z; have f11 := fact659 z
  have f12 := fact663 p; have f13 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact649 h; have f6 := fact650 h; have f7 := fact666 h
  have f8 := fact670 h; have f9 := fact672 h; have f10 := fact685 g; have f11 := fact686 g
  have f12 := fact676 z; have f13 := fact660 s; have f14 := fact678 s; have f15 := fact664 p
  have f16 := fact665 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact648 h; have f5 := fact649 h; have f6 := fact650 h; have f7 := fact666 h
  have f8 := fact670 h; have f9 := fact685 g; have f10 := fact686 g; have f11 := fact683 z
  have f12 := fact660 s; have f13 := fact678 s; have f14 := fact663 p; have f15 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact670 h; have f9 := fact687 h; have f10 := fact688 g; have f11 := fact689 g
  have f12 := fact657 z; have f13 := fact690 z; have f14 := fact660 s; have f15 := fact662 s
  have f16 := fact663 p; have f17 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact688 g; have f10 := fact667 z; have f11 := fact677 s
  have f12 := fact679 s; have f13 := fact662 s; have f14 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact670 h; have f10 := fact687 h; have f11 := fact688 g
  have f12 := fact689 g; have f13 := fact682 z; have f14 := fact677 s; have f15 := fact679 s
  have f16 := fact662 s; have f17 := fact663 p; have f18 := fact664 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (z : Outside true r (-1) true 1 4 0) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact647 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact657 z; have f7 := fact691 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 0) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact649 h
  have f4 := fact650 h; have f5 := fact666 h; have f6 := fact653 g; have f7 := fact691 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace15 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact644 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact649 h
  have f4 := fact650 h; have f5 := fact672 h; have f6 := fact673 g; have f7 := fact674 g
  have f8 := fact692 z; have f9 := fact676 z; have f10 := fact678 s; have f11 := fact693 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace16 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact669 g; have f7 := fact694 z
  have f8 := fact678 s; have f9 := fact695 s; have f10 := fact696 p; have f11 := fact697 p
  have f12 := fact693 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddMiddleFace17 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 1)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact647 h; have f5 := fact648 h; have f6 := fact649 h; have f7 := fact650 h
  have f8 := fact666 h; have f9 := fact681 h; have f10 := fact672 h; have f11 := fact673 g
  have f12 := fact674 g; have f13 := fact675 g; have f14 := fact682 z; have f15 := fact683 z
  have f16 := fact678 s; have f17 := fact662 s; have f18 := fact696 p; have f19 := fact697 p
  have f20 := fact698 p; have f21 := fact699 p; have f22 := fact693 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddMiddleFace18 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 1) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact666 h; have f7 := fact672 h
  have f8 := fact686 g; have f9 := fact667 z; have f10 := fact692 z; have f11 := fact676 z
  have f12 := fact678 s; have f13 := fact695 s; have f14 := fact696 p; have f15 := fact697 p
  have f16 := fact693 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddMiddleFace19 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact643 h; have f1 := fact644 h; have f2 := fact645 h; have f3 := fact646 h
  have f4 := fact648 h; have f5 := fact649 h; have f6 := fact650 h; have f7 := fact694 z
  have f8 := fact678 s; have f9 := fact695 s; have f10 := fact691 p; have f11 := fact696 p
  have f12 := fact697 p; have f13 := fact693 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddMiddleFace20 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 2)
    (z : Outside true r (-1) true 1 4 3) : False := by
  have f0 := fact644 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact648 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact666 h; have f7 := fact686 g
  have f8 := fact683 z; have f9 := fact678 s; have f10 := fact696 p; have f11 := fact697 p
  have f12 := fact699 p; have f13 := fact693 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddMiddleFace21 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2)
    (g : Outside true r (-1) true 1 3 3) : False := by
  have f0 := fact644 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact648 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact666 h; have f7 := fact688 g
  have f8 := fact678 s; have f9 := fact662 s; have f10 := fact696 p; have f11 := fact697 p
  have f12 := fact699 p; have f13 := fact693 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddMiddleFace22 {r : Register}
    (h : Frame true r (-1) true 1)
    (g : Outside true r (-1) true 1 3 3)
    (z : Outside true r (-1) true 1 4 2) : False := by
  have f0 := fact643 h; have f1 := fact645 h; have f2 := fact646 h; have f3 := fact647 h
  have f4 := fact649 h; have f5 := fact650 h; have f6 := fact666 h; have f7 := fact700 g
  have f8 := fact668 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame true r (-1) true 1) :
    Cover (fun i => (shape true r (-1) i).contains r true 1) := by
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
    · exact reverseOddMiddleFace3 h s p g
    · exact reverseOddMiddleFace4 h g z
    · exact reverseOddMiddleFace5 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace6 h s p g z
    · exact reverseOddMiddleFace7 h p g z
    · exact reverseOddMiddleFace8 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace9 h s p g z
    · exact reverseOddMiddleFace10 h s p g z
    · exact reverseOddMiddleFace11 h s p g z
    · exact reverseOddMiddleFace2 h p z
    · exact reverseOddMiddleFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace1 h g z
    · exact reverseOddMiddleFace14 h p g
    · exact reverseOddMiddleFace14 h p g
    · exact reverseOddMiddleFace4 h g z
    · exact reverseOddMiddleFace15 h s p g z
    · exact reverseOddMiddleFace16 h s p g z
    · exact reverseOddMiddleFace17 h s p g z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace18 h s p g z
    · exact reverseOddMiddleFace19 h s p z
    · exact reverseOddMiddleFace20 h s p g z
    · exact reverseOddMiddleFace13 h p z
    · exact reverseOddMiddleFace21 h s p g
    · exact reverseOddMiddleFace22 h g z
    · exact reverseOddMiddleFace21 h s p g

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact703 h; have f3 := fact704 h
  have f4 := fact705 h; have f5 := fact706 h; have f6 := fact707 h; have f7 := fact708 h
  have f8 := fact709 h; have f9 := fact710 g; have f10 := fact711 g; have f11 := fact712 g
  have f12 := fact713 g; have f13 := fact714 z; have f14 := fact715 z; have f15 := fact716 z
  have f16 := fact717 s; have f17 := fact718 s; have f18 := fact719 s; have f19 := fact720 p
  have f20 := fact721 p; have f21 := fact722 p; have f22 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact704 h; have f3 := fact725 h
  have f4 := fact706 h; have f5 := fact710 g; have f6 := fact726 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 1)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact704 h
  have f4 := fact725 h; have f5 := fact727 z; have f6 := fact722 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 0)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact702 h; have f1 := fact703 h; have f2 := fact728 h; have f3 := fact729 h
  have f4 := fact704 h; have f5 := fact705 h; have f6 := fact706 h; have f7 := fact730 h
  have f8 := fact708 h; have f9 := fact709 h; have f10 := fact731 h; have f11 := fact710 g
  have f12 := fact711 g; have f13 := fact712 g; have f14 := fact713 g; have f15 := fact732 z
  have f16 := fact733 s; have f17 := fact734 s; have f18 := fact717 s; have f19 := fact718 s
  have f20 := fact719 s; have f21 := fact720 p; have f22 := fact721 p; have f23 := fact722 p
  have f24 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact704 h
  have f4 := fact725 h; have f5 := fact735 g; have f6 := fact714 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact703 h; have f3 := fact728 h
  have f4 := fact736 h; have f5 := fact704 h; have f6 := fact706 h; have f7 := fact730 h
  have f8 := fact707 h; have f9 := fact737 h; have f10 := fact738 h; have f11 := fact739 g
  have f12 := fact740 g; have f13 := fact741 g; have f14 := fact742 z; have f15 := fact743 s
  have f16 := fact744 s; have f17 := fact733 s; have f18 := fact734 s; have f19 := fact717 s
  have f20 := fact718 s; have f21 := fact721 p; have f22 := fact722 p; have f23 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact703 h
  have f4 := fact704 h; have f5 := fact725 h; have f6 := fact706 h; have f7 := fact707 h
  have f8 := fact745 h; have f9 := fact738 h; have f10 := fact739 g; have f11 := fact740 g
  have f12 := fact741 g; have f13 := fact746 z; have f14 := fact743 s; have f15 := fact744 s
  have f16 := fact733 s; have f17 := fact734 s; have f18 := fact717 s; have f19 := fact718 s
  have f20 := fact721 p; have f21 := fact722 p; have f22 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 2) : False := by
  have f0 := fact728 h; have f1 := fact729 h; have f2 := fact736 h; have f3 := fact704 h
  have f4 := fact730 h; have f5 := fact737 h; have f6 := fact747 g; have f7 := fact748 g
  have f8 := fact749 s; have f9 := fact721 p; have f10 := fact722 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact728 h
  have f4 := fact736 h; have f5 := fact704 h; have f6 := fact725 h; have f7 := fact706 h
  have f8 := fact730 h; have f9 := fact737 h; have f10 := fact750 g; have f11 := fact748 g
  have f12 := fact742 z; have f13 := fact744 s; have f14 := fact733 s; have f15 := fact721 p
  have f16 := fact722 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddHighFace9 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact728 h
  have f4 := fact729 h; have f5 := fact704 h; have f6 := fact725 h; have f7 := fact706 h
  have f8 := fact730 h; have f9 := fact750 g; have f10 := fact748 g; have f11 := fact746 z
  have f12 := fact749 s; have f13 := fact744 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddHighFace10 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact703 h
  have f4 := fact728 h; have f5 := fact729 h; have f6 := fact704 h; have f7 := fact725 h
  have f8 := fact730 h; have f9 := fact751 g; have f10 := fact714 z; have f11 := fact719 s
  have f12 := fact720 p; have f13 := fact722 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem reverseOddHighFace11 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact702 h; have f1 := fact703 h; have f2 := fact728 h; have f3 := fact704 h
  have f4 := fact706 h; have f5 := fact730 h; have f6 := fact752 g; have f7 := fact753 g
  have f8 := fact726 z; have f9 := fact743 s; have f10 := fact733 s; have f11 := fact734 s
  have f12 := fact717 s; have f13 := fact718 s; have f14 := fact722 p; have f15 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddHighFace12 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact702 h; have f1 := fact703 h; have f2 := fact728 h; have f3 := fact729 h
  have f4 := fact704 h; have f5 := fact706 h; have f6 := fact730 h; have f7 := fact752 g
  have f8 := fact753 g; have f9 := fact751 g; have f10 := fact732 z; have f11 := fact743 s
  have f12 := fact733 s; have f13 := fact734 s; have f14 := fact717 s; have f15 := fact718 s
  have f16 := fact719 s; have f17 := fact720 p; have f18 := fact722 p; have f19 := fact723 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem reverseOddHighFace13 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (z : Outside true r (-1) true 2 4 0) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact704 h
  have f4 := fact725 h; have f5 := fact714 z; have f6 := fact754 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace14 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 0) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact704 h; have f3 := fact725 h
  have f4 := fact706 h; have f5 := fact710 g; have f6 := fact754 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace15 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact701 h; have f1 := fact738 h; have f2 := fact739 g; have f3 := fact740 g
  have f4 := fact755 z; have f5 := fact742 z; have f6 := fact744 s; have f7 := fact756 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace16 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact703 h
  have f4 := fact704 h; have f5 := fact705 h; have f6 := fact725 h; have f7 := fact706 h
  have f8 := fact757 h; have f9 := fact735 g; have f10 := fact758 z; have f11 := fact744 s
  have f12 := fact759 p; have f13 := fact760 p; have f14 := fact761 p; have f15 := fact762 p
  have f16 := fact756 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddHighFace17 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 1)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact701 h; have f1 := fact763 h; have f2 := fact724 h; have f3 := fact703 h
  have f4 := fact705 h; have f5 := fact725 h; have f6 := fact706 h; have f7 := fact707 h
  have f8 := fact745 h; have f9 := fact738 h; have f10 := fact739 g; have f11 := fact740 g
  have f12 := fact741 g; have f13 := fact732 z; have f14 := fact746 z; have f15 := fact744 s
  have f16 := fact764 p; have f17 := fact759 p; have f18 := fact760 p; have f19 := fact762 p
  have f20 := fact756 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseOddHighFace18 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact704 h
  have f4 := fact705 h; have f5 := fact725 h; have f6 := fact706 h; have f7 := fact738 h
  have f8 := fact750 g; have f9 := fact748 g; have f10 := fact755 z; have f11 := fact742 z
  have f12 := fact744 s; have f13 := fact759 p; have f14 := fact760 p; have f15 := fact762 p
  have f16 := fact756 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddHighFace19 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact703 h
  have f4 := fact704 h; have f5 := fact705 h; have f6 := fact725 h; have f7 := fact706 h
  have f8 := fact757 h; have f9 := fact758 z; have f10 := fact744 s; have f11 := fact754 p
  have f12 := fact759 p; have f13 := fact760 p; have f14 := fact761 p; have f15 := fact762 p
  have f16 := fact756 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddHighFace20 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 2)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact701 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact705 h
  have f4 := fact725 h; have f5 := fact707 h; have f6 := fact748 g; have f7 := fact732 z
  have f8 := fact746 z; have f9 := fact744 s; have f10 := fact754 p; have f11 := fact765 p
  have f12 := fact766 p; have f13 := fact764 p; have f14 := fact759 p; have f15 := fact760 p
  have f16 := fact762 p; have f17 := fact756 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddHighFace21 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 1) : False := by
  have f0 := fact701 h; have f1 := fact702 h; have f2 := fact724 h; have f3 := fact704 h
  have f4 := fact705 h; have f5 := fact725 h; have f6 := fact706 h; have f7 := fact753 g
  have f8 := fact726 z; have f9 := fact744 s; have f10 := fact759 p; have f11 := fact760 p
  have f12 := fact761 p; have f13 := fact762 p; have f14 := fact756 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseOddHighFace22 {r : Register}
    (h : Frame true r (-1) true 2)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 2) : False := by
  have f0 := fact702 h; have f1 := fact724 h; have f2 := fact703 h; have f3 := fact704 h
  have f4 := fact725 h; have f5 := fact706 h; have f6 := fact752 g; have f7 := fact727 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace23 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2)
    (g : Outside true r (-1) true 2 3 3)
    (z : Outside true r (-1) true 2 4 3) : False := by
  have f0 := fact701 h; have f1 := fact724 h; have f2 := fact705 h; have f3 := fact725 h
  have f4 := fact707 h; have f5 := fact753 g; have f6 := fact732 z; have f7 := fact744 s
  have f8 := fact754 p; have f9 := fact765 p; have f10 := fact766 p; have f11 := fact764 p
  have f12 := fact759 p; have f13 := fact760 p; have f14 := fact762 p; have f15 := fact756 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame true r (-1) true 2) :
    Cover (fun i => (shape true r (-1) i).contains r true 2) := by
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
    · exact reverseOddHighFace1 h g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace3 h s p g z
    · exact reverseOddHighFace4 h g z
    · exact reverseOddHighFace5 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace6 h s p g z
    · exact reverseOddHighFace7 h s p g
    · exact reverseOddHighFace8 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace9 h s g z
    · exact reverseOddHighFace10 h s p g z
    · exact reverseOddHighFace11 h s p g z
    · exact reverseOddHighFace2 h p z
    · exact reverseOddHighFace12 h s p g z
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> rcases nz with z|z|z|z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace1 h g z
    · exact reverseOddHighFace14 h p g
    · exact reverseOddHighFace14 h p g
    · exact reverseOddHighFace4 h g z
    · exact reverseOddHighFace15 h s p g z
    · exact reverseOddHighFace16 h s p g z
    · exact reverseOddHighFace17 h s p g z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace18 h s p g z
    · exact reverseOddHighFace19 h s p z
    · exact reverseOddHighFace20 h s p g z
    · exact reverseOddHighFace13 h p z
    · exact reverseOddHighFace21 h s p g z
    · exact reverseOddHighFace22 h g z
    · exact reverseOddHighFace23 h s p g z

/-- The standard copy and both head polygons have only the two common grandparents on their intersection. -/
theorem cover (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (reg : Regular r true sec)
    (sg : prev=1 ∨ prev= -1) (m : r.M ∣ r.S)
    (lat : ∀ i : Fin 5, (shape true r prev i.val).lattice r (orientation true prev) par sec) :
    Cover (fun i => (shape true r prev i).contains r par sec) := by
  have h : Frame true r prev par sec := ⟨reg,m,lat⟩
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentSharedOneBounds
