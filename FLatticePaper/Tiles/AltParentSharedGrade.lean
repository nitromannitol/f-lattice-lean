import FLatticePaper.Tiles.AltParentSharedBounds

/-! The reflected horizontal grade on the part of the even grandparent outside the odd one. -/

namespace FLatticePaper.Tiles.AltParentSharedGrade

open CorrectedRegisterDiagram CorrectedLevelTests AltParentSharedFrame AltParentSharedBounds
open scoped AltParentSharedBounds

private theorem positive_of_levels {w u T : ℤ} (nonneg : 0≤T)
    (hn : w≤ -1 → False) (h₀ : w≤0 → 0≤u → 0≤w → False)
    (h₁ : w≤1 → 2*T≤u → 1≤w → False) (h₂ : 4*T≤u → 2≤w → False) : u<2*T*w := by
  by_contra! bad
  have h : 0≤w := by
    by_contra hw
    exact hn (by omega)
  rcases (show w=0 ∨ w=1 ∨ 2≤w by omega) with hw|hw|hw
  · subst w; simp only [mul_zero] at bad; exact h₀ le_rfl bad le_rfl
  · subst w; simp only [mul_one] at bad; exact h₁ le_rfl bad le_rfl
  · have m := mul_le_mul_of_nonneg_left hw (show 0≤2*T by omega)
    exact h₂ (by linarith only [m,bad]) hw

section
open FLatticePaper.Farey

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [
      height, horizontal, shape, block, orientation, Shape.probe, Shape.line, Probe.line,
      Line.fact, bias, displacement, oldOdd, oldEven, inSector, Fin.ext_iff, Prod.smul_mk,
      mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame false r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact2 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact3 {r : Register} (b0 : Frame false r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact4 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact5 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact6 {r : Register} (b0 : Frame false r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact7 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact8 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact10 {r : Register} (b0 : height r 1 false≤ -1) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n ≤ -1 := by
  normalize_fact b0

private theorem fact11 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact12 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact13 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact14 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact15 {r : Register} (b0 : Inside false r 1 false 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact16 {r : Register} (b0 : Inside false r 1 false 0 1) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact17 {r : Register} (b0 : Inside false r 1 false 0 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact18 {r : Register} (b0 : Inside false r 1 false 0 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact19 {r : Register} (b0 : Inside false r 1 false 0 4) :
    0 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      0 := by
  normalize_fact b0 0 5

private theorem fact20 {r : Register} (b0 : Inside false r 1 false 0 4) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact21 {r : Register} (b0 : Inside false r 1 false 0 4) :
    r.M - r.T - r.T + -1 + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact22 {r : Register} (b0 : Inside false r 1 false 0 4) :
    r.M - r.T - r.T + -1 + r.T < 2 + r.X ∨ 2 * (2 * r.T) + r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 3

private theorem fact23 {r : Register} (b0 : Inside false r 1 false 0 4) :
    r.M - r.T - r.T + -1 + r.T < 1 + r.X ∨ 2 * r.T + r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 4

private theorem fact24 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact25 {r : Register} (b0 : Frame false r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact26 {r : Register} (b0 : 0≤height r 1 false) :
    0 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact27 {r : Register} (b0 : Outside false r 1 false 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact28 {r : Register} (b0 : 2*r.T≤horizontal r 1 false) :
    2 * r.T ≤ 2 * (r.X - (r.M - r.T - r.T + -1 + r.T) - 1) + (-r.n + -r.d) + (r.d - r.n) := by
  normalize_fact b0

private theorem fact29 {r : Register} (b0 : 1≤height r 1 false) :
    1 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact30 {r : Register} (b0 : 4*r.T≤horizontal r 1 false) :
    4 * r.T ≤ 2 * (r.X - (r.M - r.T - r.T + -1 + r.T) - 1) + (-r.n + -r.d) + (r.d - r.n) := by
  normalize_fact b0

private theorem fact31 {r : Register} (b0 : 2≤height r 1 false) :
    2 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact32 {r : Register} (b0 : Outside false r 1 false 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : height r 1 false≤0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n ≤ 0 := by
  normalize_fact b0

private theorem fact34 {r : Register} (b0 : height r 1 false≤1) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d + r.n ≤ 1 := by
  normalize_fact b0

private theorem fact35 {r : Register} (b0 : Outside false r 1 false 0 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact36 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact37 {r : Register} (b0 : Frame false r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact38 {r : Register} (b0 : Frame false r 1 false 0) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact39 {r : Register} (b0 : Outside false r 1 false 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact40 {r : Register} (b0 : Inside false r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact41 {r : Register} (b0 : Inside false r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact42 {r : Register} (b0 : Inside false r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact43 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact44 {r : Register} (b0 : Frame false r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact45 {r : Register} (b0 : Frame false r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact46 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact47 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact48 {r : Register} (b0 : Frame false r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact49 {r : Register} (b0 : Frame false r 1 false 1) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact50 {r : Register} (b0 : Frame false r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact51 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact52 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact53 {r : Register} (b0 : Frame false r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact54 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact55 {r : Register} (b0 : Inside false r 1 false 1 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact56 {r : Register} (b0 : Inside false r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact57 {r : Register} (b0 : Inside false r 1 false 1 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact58 {r : Register} (b0 : Inside false r 1 false 1 4) :
    r.M - r.T - r.T + -1 + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact59 {r : Register} (b0 : Inside false r 1 false 1 4) :
    r.M - r.T - r.T + -1 + r.T < 1 + r.X ∨ 2 * r.T + r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 4

private theorem fact60 {r : Register} (b0 : Inside false r 1 false 1 4) :
    r.M - r.T - r.T + -1 + r.T < r.X ∨ r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 5

private theorem fact61 {r : Register} (b0 : Outside false r 1 false 1 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Inside false r 1 false 1 4) :
    r.X ≤ r.T + 4 + r.n + (r.M - r.T - r.T + -1 + r.T) := by
  normalize_fact b0 3 0

private theorem fact63 {r : Register} (b0 : Outside false r 1 false 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Outside false r 1 false 1 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact65 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact66 {r : Register} (b0 : Outside false r 1 false 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact67 {r : Register} (b0 : Inside false r 1 false 1 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact68 {r : Register} (b0 : Frame false r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact69 {r : Register} (b0 : Inside false r 1 false 1 1) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact70 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact71 {r : Register} (b0 : Inside false r 1 false 1 2) :
    -4 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact72 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact73 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact74 {r : Register} (b0 : Inside false r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact75 {r : Register} (b0 : Frame false r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact76 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact77 {r : Register} (b0 : Frame false r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact78 {r : Register} (b0 : Frame false r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact79 {r : Register} (b0 : Frame false r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact80 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact81 {r : Register} (b0 : Frame false r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact82 {r : Register} (b0 : Frame false r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact83 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : Outside false r 1 false 2 3 0) :
    r.Y - (2 * r.T + 1) + 2 * r.n < -1 ∨ r.T - (r.M - r.T) <
      -(2 * (r.X - (1 + r.T) + (-r.d + -r.n))) := by
  normalize_fact b0 4

private theorem fact85 {r : Register} (b0 : Inside false r 1 false 2 1) :
    -1 < r.Y - 2 * r.T + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact86 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact87 {r : Register} (b0 : Inside false r 1 false 2 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n ∨ r.X - (r.M - r.T - r.T + -1 + r.T) +
      (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact88 {r : Register} (b0 : Inside false r 1 false 2 4) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact89 {r : Register} (b0 : Inside false r 1 false 2 4) :
    r.M - r.T - r.T + -1 + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact90 {r : Register} (b0 : Inside false r 1 false 2 4) :
    r.M - r.T - r.T + -1 + r.T < 1 + r.X ∨ 2 * r.T + r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 4

private theorem fact91 {r : Register} (b0 : Inside false r 1 false 2 4) :
    r.M - r.T - r.T + -1 + r.T < r.X ∨ r.Y ≤ -2 + (r.M - 2 * r.T) + 1 := by
  normalize_fact b0 2 5

private theorem fact92 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact93 {r : Register} (b0 : Outside false r 1 false 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact94 {r : Register} (b0 : Outside false r 1 false 2 3 2) :
    r.X ≤ 4 + (1 + r.T) := by
  normalize_fact b0 0

private theorem fact95 {r : Register} (b0 : Frame false r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact96 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M - r.T - r.T + r.n < r.X - (1 + r.T) ∨ r.X - (1 + r.T) < r.M - r.T - r.T + r.n ∨ r.Y -
      (2 * r.T + 1) + (r.d + r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (r.d + r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact97 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Outside false r 1 false 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (r.d + r.n) + 2 := by
  normalize_fact b0 6

private theorem fact99 {r : Register} (b0 : Frame false r 1 false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact100 {r : Register} (b0 : Inside false r 1 false 2 1) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact101 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact103 {r : Register} (b0 : Inside false r 1 false 2 2) :
    -4 < r.Y - (r.M + 1) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact104 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.Y - (r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact105 {r : Register} (b0 : Inside false r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact106 {r : Register} (b0 : Inside false r 1 false 2 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact107 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact108 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact109 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact110 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact111 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact112 {r : Register} (b0 : Frame false r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact113 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact114 {r : Register} (b0 : height r 1 true≤ -1) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d ≤ -1 := by
  normalize_fact b0

private theorem fact115 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact116 {r : Register} (b0 : Inside false r 1 true 0 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact117 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.Y ≤ r.M + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact118 {r : Register} (b0 : Inside false r 1 true 0 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact119 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact120 {r : Register} (b0 : Inside false r 1 true 0 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Inside false r 1 true 0 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -r.T := by
  normalize_fact b0 0 4

private theorem fact122 {r : Register} (b0 : Inside false r 1 true 0 4) :
    r.Y ≤ 2 * r.T + 4 + (-2 + (r.M - 2 * r.T) + 1) := by
  normalize_fact b0 1 0

private theorem fact123 {r : Register} (b0 : Inside false r 1 true 0 4) :
    -4 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact124 {r : Register} (b0 : Inside false r 1 true 0 4) :
    -4 < r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 *
      r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact125 {r : Register} (b0 : Inside false r 1 true 0 4) :
    0 < r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 *
      r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact126 {r : Register} (b0 : 0≤horizontal r 1 true) :
    0 ≤ 2 * (r.X - (r.M - r.T - r.T + -1 + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0

private theorem fact127 {r : Register} (b0 : 0≤height r 1 true) :
    0 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact128 {r : Register} (b0 : Outside false r 1 true 0 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : height r 1 true≤1) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d ≤ 1 := by
  normalize_fact b0

private theorem fact130 {r : Register} (b0 : 2*r.T≤horizontal r 1 true) :
    2 * r.T ≤ 2 * (r.X - (r.M - r.T - r.T + -1 + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0

private theorem fact131 {r : Register} (b0 : 1≤height r 1 true) :
    1 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact132 {r : Register} (b0 : 4*r.T≤horizontal r 1 true) :
    4 * r.T ≤ 2 * (r.X - (r.M - r.T - r.T + -1 + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0

private theorem fact133 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact134 {r : Register} (b0 : Outside false r 1 true 0 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact135 {r : Register} (b0 : height r 1 true≤0) :
    r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d ≤ 0 := by
  normalize_fact b0

private theorem fact136 {r : Register} (b0 : Outside false r 1 true 0 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact137 {r : Register} (b0 : Frame false r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact138 {r : Register} (b0 : 2≤height r 1 true) :
    2 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact139 {r : Register} (b0 : Frame false r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact140 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact141 {r : Register} (b0 : Frame false r 1 true 0) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ r.X - (1 + r.T) + r.n < r.M - r.T - r.T ∨ r.Y -
      (2 * r.T + 1) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact142 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ 0 < r.Y - (2 * r.T + 1) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact143 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact144 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact146 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -4 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact147 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.Y ≤ r.M + 4 + (r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact148 {r : Register} (b0 : Inside false r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact149 {r : Register} (b0 : Inside false r 1 true 0 2) :
    -3 < r.Y - (r.M + 1) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact150 {r : Register} (b0 : Outside false r 1 true 0 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact151 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact152 {r : Register} (b0 : Frame false r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact153 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact154 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact155 {r : Register} (b0 : Frame false r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact156 {r : Register} (b0 : Frame false r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact157 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact158 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact159 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact160 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact161 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact162 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact163 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact164 {r : Register} (b0 : Inside false r 1 true 1 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact165 {r : Register} (b0 : Inside false r 1 true 1 1) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact166 {r : Register} (b0 : Inside false r 1 true 1 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact167 {r : Register} (b0 : Inside false r 1 true 1 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -r.T := by
  normalize_fact b0 0 4

private theorem fact168 {r : Register} (b0 : Inside false r 1 true 1 4) :
    -4 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : Inside false r 1 true 1 4) :
    0 < r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + 2 *
      r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact170 {r : Register} (b0 : Frame false r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact171 {r : Register} (b0 : Outside false r 1 true 1 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact172 {r : Register} (b0 : Inside false r 1 true 1 4) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact173 {r : Register} (b0 : Outside false r 1 true 1 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact174 {r : Register} (b0 : Outside false r 1 true 1 3 2) :
    r.X - (1 + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact175 {r : Register} (b0 : Frame false r 1 true 1) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ r.X - (1 + r.T) + r.n < r.M - r.T - r.T ∨ r.Y -
      (2 * r.T + 1) + (-r.d - r.n) + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + (-r.d - r.n) + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact176 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T < r.X - (1 + r.T) + r.n ∨ 0 < r.Y - (2 * r.T + 1) + (-r.d + -r.n) + 2 := by
  normalize_fact b0 5

private theorem fact177 {r : Register} (b0 : Outside false r 1 true 1 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) +
      (-r.d + -r.n) + 2 := by
  normalize_fact b0 6

private theorem fact178 {r : Register} (b0 : Inside false r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact179 {r : Register} (b0 : Inside false r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact180 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact181 {r : Register} (b0 : Frame false r 1 true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact182 {r : Register} (b0 : Frame false r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact183 {r : Register} (b0 : Frame false r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact184 {r : Register} (b0 : Frame false r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact185 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact186 {r : Register} (b0 : Frame false r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact187 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact188 {r : Register} (b0 : Frame false r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact189 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) < -2 ∨ r.X - (1 + r.T) + r.d < r.M - r.T - r.T := by
  normalize_fact b0 3

private theorem fact190 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact191 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -4 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 4 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact192 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -3 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 3 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact193 {r : Register} (b0 : Inside false r 1 true 2 1) :
    -2 < r.Y - 2 * r.T + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact194 {r : Register} (b0 : Inside false r 1 true 2 1) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact195 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact196 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -4 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact197 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -3 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -(3 * r.T) := by
  normalize_fact b0 0 2

private theorem fact198 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -2 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -(2 * r.T) := by
  normalize_fact b0 0 3

private theorem fact199 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      -r.T := by
  normalize_fact b0 0 4

private theorem fact200 {r : Register} (b0 : Inside false r 1 true 2 4) :
    r.Y ≤ 2 * r.T + 4 + (-2 + (r.M - 2 * r.T) + 1) := by
  normalize_fact b0 1 0

private theorem fact201 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -4 ≤ r.X - (r.M - r.T - r.T + -1 + r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact202 {r : Register} (b0 : Inside false r 1 true 2 4) :
    -1 < r.X - (r.M - r.T - r.T + -1 + r.T) + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T) + 1) + (-r.d - r.n)
      ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact203 {r : Register} (b0 : Frame false r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact204 {r : Register} (b0 : Outside false r 1 true 2 3 0) :
    r.Y - (2 * r.T + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact205 {r : Register} (b0 : Inside false r 1 true 2 1) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact206 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact207 {r : Register} (b0 : Frame false r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact208 {r : Register} (b0 : Outside false r 1 true 2 3 1) :
    r.M ≤ 4 + (r.Y - (2 * r.T + 1)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : Inside false r 1 true 2 4) :
    r.X - (r.M - r.T - r.T + -1 + r.T) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact210 {r : Register} (b0 : Outside false r 1 true 2 3 2) :
    r.X - (1 + r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : Frame false r 1 true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact212 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - r.T - r.T < 1 + (r.X - (1 + r.T) + (r.d + -r.n)) ∨ r.X - (1 + r.T) + (r.d + -r.n) -
      (r.M - r.T - r.T) < -1 ∨ r.Y - (2 * r.T + 1) + 2 * r.d + 2 + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.Y -
      (2 * r.T + 1) + 2 * r.d + 2 + 2 * r.T := by
  normalize_fact gap b0 3 3 (-1) 1

private theorem fact213 {r : Register} (b0 : Frame false r 1 true 2) :
    r.M - r.T - r.T < r.X - (1 + r.T) + (r.d + -r.n) ∨ r.X - (1 + r.T) + (r.d + -r.n) < r.M - r.T -
      r.T ∨ r.Y - (2 * r.T + 1) + 2 * r.d + 2 ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + 1) + 2 * r.d + 2 := by
  normalize_fact gap b0 3 3 0 0

private theorem fact214 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M ≤ 4 + (r.X - (1 + r.T) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact215 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + (r.d + -r.n)) < 1 ∨ r.M - 2 * r.T < r.Y - (2 * r.T + 1) + 2
      * r.d + 2 := by
  normalize_fact b0 6

private theorem fact216 {r : Register} (b0 : Outside false r 1 true 2 3 3) :
    r.M - r.T - r.T - (r.X - (1 + r.T) + (r.d + -r.n)) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y -
      (2 * r.T + 1) + 2 * r.d + 2 := by
  normalize_fact b0 7

private theorem fact217 {r : Register} (b0 : Inside false r 1 true 2 4) :
    0 < r.Y - (-2 + (r.M - 2 * r.T) + 1) + (r.d - r.n) ∨ r.X - (r.M - r.T - r.T + -1 + r.T) + r.d ≤
      0 := by
  normalize_fact b0 0 5

private theorem fact218 {r : Register} (b0 : Inside false r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact219 {r : Register} (b0 : Inside false r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact220 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact221 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact222 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact223 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact224 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact225 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact226 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact227 {r : Register} (b0 : Frame false r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact228 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact229 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact230 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact231 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact232 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    -2 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.T + r.T + -1 + (1 - r.T + 1) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact233 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    r.X ≤ r.T + 4 + r.n + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 3 0

private theorem fact234 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) < r.T + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact235 {r : Register} (b0 : 0≤horizontal r (-1) false) :
    0 ≤ r.n - r.d + (r.d + r.n + -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1))) := by
  normalize_fact b0

private theorem fact236 {r : Register} (b0 : 0≤height r (-1) false) :
    0 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact237 {r : Register} (b0 : Outside false r (-1) false 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact238 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact239 {r : Register} (b0 : Frame false r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact240 {r : Register} (b0 : 2*r.T≤horizontal r (-1) false) :
    2 * r.T ≤ r.n - r.d + (r.d + r.n + -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1))) := by
  normalize_fact b0

private theorem fact241 {r : Register} (b0 : 1≤height r (-1) false) :
    1 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact242 {r : Register} (b0 : 4*r.T≤horizontal r (-1) false) :
    4 * r.T ≤ r.n - r.d + (r.d + r.n + -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1))) := by
  normalize_fact b0

private theorem fact243 {r : Register} (b0 : 2≤height r (-1) false) :
    2 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d + r.n := by
  normalize_fact b0

private theorem fact244 {r : Register} (b0 : height r (-1) false≤ -1) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d + r.n ≤ -1 := by
  normalize_fact b0

private theorem fact245 {r : Register} (b0 : Outside false r (-1) false 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T) + 2 * r.n) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact246 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    r.T + r.T + -1 + (1 - r.T + 1) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact247 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact248 {r : Register} (b0 : Frame false r (-1) false 0) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact249 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact250 {r : Register} (b0 : Outside false r (-1) false 0 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact251 {r : Register} (b0 : Outside false r (-1) false 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : Frame false r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact253 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact254 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact255 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact256 {r : Register} (b0 : height r (-1) false≤0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d + r.n ≤ 0 := by
  normalize_fact b0

private theorem fact257 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -4 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact258 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    r.Y - (-2 + r.M + 1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact259 {r : Register} (b0 : Inside false r (-1) false 0 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact260 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact261 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact262 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact263 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact264 {r : Register} (b0 : Frame false r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact265 {r : Register} (b0 : Frame false r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact266 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact267 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact268 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact269 {r : Register} (b0 : Outside false r (-1) false 1 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 0 ∨ 0 < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact270 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact271 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -4 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact272 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -3 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact273 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -2 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact274 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    -1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact275 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact276 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact277 {r : Register} (b0 : Inside false r (-1) false 1 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ∨ r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact278 {r : Register} (b0 : Inside false r (-1) false 1 4) :
    r.X ≤ r.T + 4 + r.n + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 3 0

private theorem fact279 {r : Register} (b0 : Inside false r (-1) false 1 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) < r.T + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact280 {r : Register} (b0 : Inside false r (-1) false 1 4) :
    r.T + r.T + -1 + (1 - r.T + 1) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact281 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact282 {r : Register} (b0 : Outside false r (-1) false 1 3 1) :
    r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact283 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact284 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact285 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact287 {r : Register} (b0 : Outside false r (-1) false 1 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact288 {r : Register} (b0 : Frame false r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact289 {r : Register} (b0 : Outside false r (-1) false 1 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact290 {r : Register} (b0 : Outside false r (-1) false 1 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact291 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact292 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact293 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact294 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -4 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact295 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact296 {r : Register} (b0 : Inside false r (-1) false 1 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact297 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    -3 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact298 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact299 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact300 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact301 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact302 {r : Register} (b0 : Frame false r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact303 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact304 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 0 ∨ 0 < r.X - (r.T + r.T + -1) + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact305 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact306 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -4 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact307 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -3 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact308 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -2 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤
      -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact309 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    -1 < r.Y - (-2 + 2 * r.T) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact310 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact311 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact312 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact313 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    -1 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + 2 * r.n ∨ r.n + r.d +
      (r.T + r.T + -1 + (1 - r.T + 1) - r.X) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact314 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact315 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    r.T + r.T + -1 + (1 - r.T + 1) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact316 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    r.X ≤ r.T + 4 + r.n + (r.T + r.T + -1 + (1 - r.T + 1)) := by
  normalize_fact b0 3 0

private theorem fact317 {r : Register} (b0 : Inside false r (-1) false 2 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) < r.T + r.n ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact318 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact319 {r : Register} (b0 : Frame false r (-1) false 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact320 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact321 {r : Register} (b0 : Outside false r (-1) false 2 3 0) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact322 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact323 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact324 {r : Register} (b0 : Outside false r (-1) false 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T) + (r.d - r.n)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact325 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.T + r.T < r.X + 1 ∨ r.X + 1 < r.T + r.T ∨ 2 + r.Y ≤ 2 * r.T ∨ r.M ≤ r.Y - (-2 + 2 * r.T) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact326 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X + 1 < r.T + r.T ∨ 2 * r.T < 2 + r.Y := by
  normalize_fact b0 5

private theorem fact327 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X - (r.T + r.T + -1) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) := by
  normalize_fact b0 6

private theorem fact328 {r : Register} (b0 : Outside false r (-1) false 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + -r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact329 {r : Register} (b0 : Frame false r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact330 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact331 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact332 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact333 {r : Register} (b0 : Outside false r (-1) false 2 3 2) :
    r.X ≤ 4 + (r.T + r.T + -1) := by
  normalize_fact b0 0

private theorem fact334 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -4 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact335 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    -3 < r.Y - (-2 + r.M + 1) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact336 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.Y - (-2 + r.M + 1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact337 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact338 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact339 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact340 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact341 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact342 {r : Register} (b0 : Frame false r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact343 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact344 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact345 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact346 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact347 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    -2 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.T + r.T + -1 + (1 - r.T + 1) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact348 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    r.Y ≤ 2 * r.T + 4 + (-2 + (r.M - 2 * r.T + 1)) := by
  normalize_fact b0 1 0

private theorem fact349 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    -4 ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact350 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact351 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n < 3 + r.T ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact352 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n < 2 + r.T ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact353 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n < 1 + r.T ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact354 {r : Register} (b0 : 0≤horizontal r (-1) true) :
    2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1) ≤ r.n - r.d := by
  normalize_fact b0

private theorem fact355 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact356 {r : Register} (b0 : Inside false r (-1) true 0 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact357 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact358 {r : Register} (b0 : 2*r.T≤horizontal r (-1) true) :
    2 * r.T + 2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1) ≤ r.n - r.d := by
  normalize_fact b0

private theorem fact359 {r : Register} (b0 : 1≤height r (-1) true) :
    1 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact360 {r : Register} (b0 : Outside false r (-1) true 0 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact362 {r : Register} (b0 : 4*r.T≤horizontal r (-1) true) :
    4 * r.T + 2 * (r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + 1) ≤ r.n - r.d := by
  normalize_fact b0

private theorem fact363 {r : Register} (b0 : height r (-1) true≤ -1) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d ≤ -1 := by
  normalize_fact b0

private theorem fact364 {r : Register} (b0 : Outside false r (-1) true 0 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact365 {r : Register} (b0 : Frame false r (-1) true 0) :
    0 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact366 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d + 2 * r.T
      := by
  normalize_fact gap b0 3 2 1 1

private theorem fact367 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact368 {r : Register} (b0 : Outside false r (-1) true 0 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (-2 + 2 * r.T) + 2 * r.d
      := by
  normalize_fact b0 7

private theorem fact369 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact370 {r : Register} (b0 : Outside false r (-1) true 0 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact372 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact373 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact374 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact375 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact376 {r : Register} (b0 : Frame false r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact377 {r : Register} (b0 : 2≤height r (-1) true) :
    2 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact378 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    r.Y ≤ r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact379 {r : Register} (b0 : height r (-1) true≤0) :
    r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d ≤ 0 := by
  normalize_fact b0

private theorem fact380 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -3 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(3 * (r.M - r.T)) := by
  normalize_fact b0 0 2

private theorem fact381 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -2 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(2 * (r.M - r.T)) := by
  normalize_fact b0 0 3

private theorem fact382 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact383 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact384 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact385 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact386 {r : Register} (b0 : Frame false r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact387 {r : Register} (b0 : Frame false r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact388 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact389 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact390 {r : Register} (b0 : Frame false r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact391 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact392 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact393 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact394 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact395 {r : Register} (b0 : Inside false r (-1) true 1 4) :
    -2 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.T + r.T + -1 + (1 - r.T + 1) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact396 {r : Register} (b0 : Inside false r (-1) true 1 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact397 {r : Register} (b0 : Inside false r (-1) true 1 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n < 1 + r.T ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact398 {r : Register} (b0 : Inside false r (-1) true 1 4) :
    -4 ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact399 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact400 {r : Register} (b0 : Frame false r (-1) true 1) :
    0 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 0 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact gap b0 3 2 0 0

private theorem fact401 {r : Register} (b0 : Frame false r (-1) true 1) :
    1 < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.Y -
      (-2 + 2 * r.T) + 2 * r.d + 2 * r.T ≤ r.M ∨ 2 * r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d + 2 * r.T
      := by
  normalize_fact gap b0 3 2 1 1

private theorem fact402 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact403 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact404 {r : Register} (b0 : Outside false r (-1) true 1 3 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) < 2 ∨ 2 * (r.M - 2 * r.T) < r.Y - (-2 + 2 * r.T) + 2 * r.d
      := by
  normalize_fact b0 7

private theorem fact405 {r : Register} (b0 : Outside false r (-1) true 1 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + r.n) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact406 {r : Register} (b0 : Outside false r (-1) true 1 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact407 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact408 {r : Register} (b0 : 0≤height r (-1) true) :
    0 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) - 2 * r.T + r.d := by
  normalize_fact b0

private theorem fact409 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact410 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact411 {r : Register} (b0 : Inside false r (-1) true 1 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact412 {r : Register} (b0 : Frame false r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact413 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact414 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact415 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact416 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact417 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact418 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact419 {r : Register} (b0 : Frame false r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact420 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact421 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact422 {r : Register} (b0 : Outside false r (-1) true 2 3 0) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 1 ∨ r.M - r.T - r.T < 2 * (r.X - (r.T + r.T + -1) + r.d) :=
      by
  normalize_fact b0 6

private theorem fact423 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 < r.Y - (-2 + 2 * r.T) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact424 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact425 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact426 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact427 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    -2 < r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) ∨ r.T + r.T + -1 + (1 - r.T + 1) - r.X + 2 *
      r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact428 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    r.Y ≤ 2 * r.T + 4 + (-2 + (r.M - 2 * r.T + 1)) := by
  normalize_fact b0 1 0

private theorem fact429 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    -4 ≤ r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + r.n := by
  normalize_fact b0 2 0

private theorem fact430 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact431 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) < 2 + r.T ∨ r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + 2 * r.d + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact432 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) < 1 + r.T ∨ r.Y -
      (-2 + (r.M - 2 * r.T + 1)) + 2 * r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact433 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    r.X - (r.T + r.T + -1 + (1 - r.T + 1)) + (r.d + -r.n) < r.T ∨ r.Y - (-2 + (r.M - 2 * r.T + 1)) +
      2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact434 {r : Register} (b0 : Inside false r (-1) true 2 4) :
    -4 ≤ r.Y - (-2 + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact435 {r : Register} (b0 : Outside false r (-1) true 2 3 1) :
    r.M ≤ 4 + (r.Y - (-2 + 2 * r.T)) + 2 * r.T := by
  normalize_fact b0 0

private theorem fact436 {r : Register} (b0 : Frame false r (-1) true 2) :
    0 < r.X - (r.T + r.T + -1) + r.n ∨ r.X - (r.T + r.T + -1) + r.n < 0 ∨ r.Y - (-2 + 2 * r.T) +
      (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact437 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n < 0 ∨ 0 < r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 5

private theorem fact438 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n < 1 ∨ r.M - 2 * r.T < r.Y - (-2 + 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact439 {r : Register} (b0 : Outside false r (-1) true 2 3 3) :
    r.M ≤ 4 + (r.X - (r.T + r.T + -1) + (r.d + -r.n)) + r.T + r.T := by
  normalize_fact b0 0

private theorem fact440 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact441 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact442 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact443 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    -4 < r.Y - (-2 + r.M + 1) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact444 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    r.Y ≤ r.M + 4 + (-2 + r.M + 1) := by
  normalize_fact b0 1 0

private theorem fact445 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact446 {r : Register} (b0 : Outside false r (-1) true 2 3 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ 4 := by
  normalize_fact b0 0

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 0)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 h; have f6 := fact6 h; have f7 := fact7 h; have f8 := fact8 h; have f9 := fact9 h
  have f10 := fact10 b0; have f11 := fact11 g; have f12 := fact12 p; have f13 := fact13 p
  have f14 := fact14 p; have f15 := fact15 p; have f16 := fact16 p; have f17 := fact17 p
  have f18 := fact18 z; have f19 := fact19 z; have f20 := fact20 z; have f21 := fact21 z
  have f22 := fact22 z; have f23 := fact23 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 0)
    (b2 : 0≤height r 1 false) : False := by
  have f0 := fact24 h; have f1 := fact4 h; have f2 := fact7 h; have f3 := fact25 h
  have f4 := fact8 h; have f5 := fact26 b2; have f6 := fact27 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (b1 : 2*r.T≤horizontal r 1 false)
    (b2 : 1≤height r 1 false) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact7 h; have f3 := fact8 h
  have f4 := fact28 b1; have f5 := fact29 b2; have f6 := fact27 g; have f7 := fact16 p
  have f8 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 0)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact30 b0
  have f4 := fact31 b1; have f5 := fact27 g; have f6 := fact16 p; have f7 := fact17 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact0 h; have f1 := fact5 h; have f2 := fact10 b0; have f3 := fact32 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact0 h; have f1 := fact5 h; have f2 := fact33 b0; have f3 := fact32 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 1)
    (b0 : height r 1 false≤1) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact34 b0
  have f4 := fact32 g; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenLowFace7 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact8 h; have f3 := fact30 b0
  have f4 := fact31 b1; have f5 := fact17 p; have f6 := fact20 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace8 {r : Register}
    (h : Frame false r 1 false 0)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 2) : False := by
  have f0 := fact24 h; have f1 := fact4 h; have f2 := fact7 h; have f3 := fact25 h
  have f4 := fact8 h; have f5 := fact35 g; have f6 := fact21 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace9 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (g : Outside false r 1 false 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  have f0 := fact36 h; have f1 := fact37 h; have f2 := fact28 b1; have f3 := fact35 g
  have f4 := fact17 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenLowFace10 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Outside false r 1 false 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  have f0 := fact36 h; have f1 := fact37 h; have f2 := fact30 b0; have f3 := fact35 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace11 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact6 h; have f3 := fact8 h; have f4 := fact9 h
  have f5 := fact38 h; have f6 := fact10 b0; have f7 := fact39 g; have f8 := fact12 p
  have f9 := fact13 p; have f10 := fact14 p; have f11 := fact15 p; have f12 := fact16 p
  have f13 := fact17 p; have f14 := fact18 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenLowFace12 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (z : Inside false r 1 false 0 4)
    (g : Outside false r 1 false 0 3 3)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact24 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact38 h; have f6 := fact33 b0; have f7 := fact39 g
  have f8 := fact12 p; have f9 := fact17 p; have f10 := fact20 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenLowFace13 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 1)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  have f0 := fact24 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact7 h
  have f4 := fact8 h; have f5 := fact28 b1; have f6 := fact17 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLowFace14 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact36 h; have f1 := fact10 b0; have f2 := fact40 p; clear * - f0 f1 f2
  all_goals omega

private theorem directEvenLowFace15 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact4 h; have f1 := fact8 h; have f2 := fact33 b0; have f3 := fact40 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace16 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (b0 : height r 1 false≤1) : False := by
  have f0 := fact4 h; have f1 := fact8 h; have f2 := fact34 b0; have f3 := fact40 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace17 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (g : Outside false r 1 false 0 3 0)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact5 h; have f3 := fact30 b0
  have f4 := fact31 b1; have f5 := fact27 g; have f6 := fact41 p; have f7 := fact42 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenLowFace18 {r : Register}
    (h : Frame false r 1 false 0)
    (p : Inside false r 1 false 0 2)
    (z : Inside false r 1 false 0 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  have f0 := fact2 h; have f1 := fact4 h; have f2 := fact8 h; have f3 := fact30 b0
  have f4 := fact40 p; have f5 := fact42 p; have f6 := fact20 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenLowFace0 h p z g b0
    · intro _ _ b2; exact directEvenLowFace1 h g b2
    · intro _ b1 b2; exact directEvenLowFace2 h p g b1 b2
    · intro b0 b1; exact directEvenLowFace3 h p g b0 b1
    · intro b0; exact directEvenLowFace4 h g b0
    · intro b0 _ _; exact directEvenLowFace5 h g b0
    · intro b0 _ _; exact directEvenLowFace6 h g b0
    · intro b0 b1; exact directEvenLowFace7 h p z b0 b1
    · intro _; exact directEvenLowFace8 h z g
    · intro _ _ _; exact directEvenLowFace8 h z g
    · intro _ b1 _; exact directEvenLowFace9 h p g b1
    · intro b0 _; exact directEvenLowFace10 h g b0
    · intro b0; exact directEvenLowFace11 h p z g b0
    · intro b0 _ _; exact directEvenLowFace12 h p z g b0
    · intro _ b1 _; exact directEvenLowFace13 h p b1
    · intro b0 b1; exact directEvenLowFace7 h p z b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 b1; exact directEvenLowFace17 h p g b0 b1
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace5 h g b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace18 h p z b0
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace10 h g b0
    · intro b0; exact directEvenLowFace14 h p b0
    · intro b0 _ _; exact directEvenLowFace15 h p b0
    · intro b0 _ _; exact directEvenLowFace16 h p b0
    · intro b0 _; exact directEvenLowFace18 h p z b0

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 0)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact43 h; have f1 := fact44 h; have f2 := fact45 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact50 h
  have f8 := fact51 h; have f9 := fact52 h; have f10 := fact53 h; have f11 := fact10 b0
  have f12 := fact54 g; have f13 := fact55 p; have f14 := fact56 p; have f15 := fact57 z
  have f16 := fact58 z; have f17 := fact59 z; have f18 := fact60 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 0)
    (b2 : 0≤height r 1 false) : False := by
  have f0 := fact43 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact26 b2; have f7 := fact61 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact48 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact28 b1; have f7 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (z : Inside false r 1 false 1 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  have f0 := fact46 h; have f1 := fact47 h; have f2 := fact48 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact30 b0; have f7 := fact62 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact10 b0; have f6 := fact63 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 1)
    (b0 : height r 1 false≤1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 2) : False := by
  have f0 := fact43 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact64 g
  have f8 := fact58 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenMiddleFace8 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (z : Inside false r 1 false 1 4)
    (g : Outside false r 1 false 1 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact44 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact47 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact65 h; have f7 := fact10 b0
  have f8 := fact66 g; have f9 := fact55 p; have f10 := fact56 p; have f11 := fact67 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenMiddleFace9 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 1)
    (g : Outside false r 1 false 1 3 3)
    (b0 : height r 1 false≤0)
    (b2 : 0≤height r 1 false) : False := by
  have f0 := fact43 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact47 h
  have f4 := fact48 h; have f5 := fact50 h; have f6 := fact51 h; have f7 := fact52 h
  have f8 := fact68 h; have f9 := fact65 h; have f10 := fact33 b0; have f11 := fact26 b2
  have f12 := fact66 g; have f13 := fact69 p; have f14 := fact56 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directEvenMiddleFace10 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact43 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact10 b0; have f6 := fact70 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenMiddleFace11 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact43 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact33 b0; have f7 := fact70 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace12 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Outside false r 1 false 1 3 0)
    (b2 : 1≤height r 1 false) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact29 b2; have f7 := fact61 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace13 {r : Register}
    (h : Frame false r 1 false 1)
    (p : Inside false r 1 false 1 2)
    (z : Inside false r 1 false 1 4)
    (b0 : height r 1 false≤1) : False := by
  have f0 := fact43 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact34 b0
  have f8 := fact71 p; have f9 := fact72 p; have f10 := fact73 p; have f11 := fact74 p
  have f12 := fact67 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenMiddleFace0 h p z g b0
    · intro _ _ b2; exact directEvenMiddleFace1 h g b2
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace4 h g b0
    · intro b0 _ _; exact directEvenMiddleFace5 h g b0
    · intro b0 _ _; exact directEvenMiddleFace6 h g b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro _; exact directEvenMiddleFace7 h z g
    · intro _ _ _; exact directEvenMiddleFace7 h z g
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace8 h p z g b0
    · intro b0 _ b2; exact directEvenMiddleFace9 h p g b0 b2
    · intro _ b1 _; exact directEvenMiddleFace2 h p b1
    · intro b0 _; exact directEvenMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro _ _ b2; exact directEvenMiddleFace12 h g b2
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro b0 _ _; exact directEvenMiddleFace6 h g b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro _ _ _; exact directEvenMiddleFace7 h z g
    · intro b0 _; exact directEvenMiddleFace3 h z b0
    · intro b0; exact directEvenMiddleFace10 h p b0
    · intro b0 _ _; exact directEvenMiddleFace11 h p b0
    · intro b0 _ _; exact directEvenMiddleFace13 h p z b0
    · intro b0 _; exact directEvenMiddleFace3 h z b0

private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 0) : False := by
  have f0 := fact75 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact79 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact82 h
  have f8 := fact83 g; have f9 := fact84 g; have f10 := fact85 p; have f11 := fact86 p
  have f12 := fact87 z; have f13 := fact88 z; have f14 := fact89 z; have f15 := fact90 z
  have f16 := fact91 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 0)
    (b2 : 0≤height r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact26 b2; have f6 := fact83 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (b1 : 2*r.T≤horizontal r 1 false)
    (b2 : 1≤height r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact78 h; have f2 := fact80 h; have f3 := fact28 b1
  have f4 := fact29 b2; have f5 := fact86 p; have f6 := fact88 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact78 h; have f2 := fact80 h; have f3 := fact30 b0
  have f4 := fact31 b1; have f5 := fact92 p; have f6 := fact86 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact79 h; have f1 := fact10 b0; have f2 := fact93 g; clear * - f0 f1 f2
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact33 b0; have f5 := fact93 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact94 g; have f6 := fact89 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (g : Outside false r 1 false 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  have f0 := fact79 h; have f1 := fact95 h; have f2 := fact28 b1; have f3 := fact94 g
  have f4 := fact86 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenHighFace8 {r : Register}
    (h : Frame false r 1 false 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 false)
    (b1 : 2≤height r 1 false) : False := by
  have f0 := fact95 h; have f1 := fact30 b0; have f2 := fact31 b1; have f3 := fact94 g
  have f4 := fact88 z; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenHighFace9 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 3)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact75 h; have f1 := fact76 h; have f2 := fact77 h; have f3 := fact78 h
  have f4 := fact79 h; have f5 := fact80 h; have f6 := fact81 h; have f7 := fact96 h
  have f8 := fact10 b0; have f9 := fact97 g; have f10 := fact98 g; have f11 := fact85 p
  have f12 := fact86 p; have f13 := fact87 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  all_goals omega

private theorem directEvenHighFace10 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 1)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 3)
    (b0 : height r 1 false≤0)
    (b2 : 0≤height r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact78 h; have f3 := fact80 h
  have f4 := fact81 h; have f5 := fact99 h; have f6 := fact96 h; have f7 := fact33 b0
  have f8 := fact26 b2; have f9 := fact98 g; have f10 := fact100 p; have f11 := fact86 p
  have f12 := fact88 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directEvenHighFace11 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (b0 : height r 1 false≤ -1) : False := by
  have f0 := fact76 h; have f1 := fact80 h; have f2 := fact10 b0; have f3 := fact101 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace12 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (b0 : height r 1 false≤0) : False := by
  have f0 := fact76 h; have f1 := fact80 h; have f2 := fact33 b0; have f3 := fact101 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace13 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (g : Outside false r 1 false 2 3 0) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact82 h; have f5 := fact83 g; have f6 := fact101 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace14 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (b0 : 4*r.T≤horizontal r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact78 h; have f2 := fact80 h; have f3 := fact30 b0
  have f4 := fact101 p; have f5 := fact102 p; have f6 := fact88 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace15 {r : Register}
    (h : Frame false r 1 false 2)
    (g : Outside false r 1 false 2 3 1)
    (b0 : height r 1 false≤1) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact80 h; have f3 := fact81 h
  have f4 := fact34 b0; have f5 := fact93 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenHighFace16 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (g : Outside false r 1 false 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 false) : False := by
  have f0 := fact76 h; have f1 := fact78 h; have f2 := fact80 h; have f3 := fact82 h
  have f4 := fact28 b1; have f5 := fact94 g; have f6 := fact101 p; have f7 := fact88 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenHighFace17 {r : Register}
    (h : Frame false r 1 false 2)
    (p : Inside false r 1 false 2 2)
    (z : Inside false r 1 false 2 4)
    (b0 : height r 1 false≤1) : False := by
  have f0 := fact76 h; have f1 := fact80 h; have f2 := fact82 h; have f3 := fact34 b0
  have f4 := fact103 p; have f5 := fact104 p; have f6 := fact105 p; have f7 := fact102 p
  have f8 := fact106 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r false 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 false<2*r.T*(height r 1 false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact directEvenHighFace0 h p z g
    · intro _ _ b2; exact directEvenHighFace1 h g b2
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
    · intro b0; exact directEvenHighFace4 h g b0
    · intro b0 _ _; exact directEvenHighFace5 h g b0
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
    · intro _; exact directEvenHighFace6 h z g
    · intro _ _ _; exact directEvenHighFace6 h z g
    · intro _ b1 _; exact directEvenHighFace7 h p g b1
    · intro b0 b1; exact directEvenHighFace8 h z g b0 b1
    · intro b0; exact directEvenHighFace9 h p z g b0
    · intro b0 _ b2; exact directEvenHighFace10 h p z g b0 b2
    · intro _ b1 b2; exact directEvenHighFace2 h p z b1 b2
    · intro b0 b1; exact directEvenHighFace3 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro _ _ _; exact directEvenHighFace13 h p g
    · intro b0 _; exact directEvenHighFace14 h p z b0
    · intro b0; exact directEvenHighFace4 h g b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro b0 _ _; exact directEvenHighFace15 h g b0
    · intro b0 _; exact directEvenHighFace14 h p z b0
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro _ b1 _; exact directEvenHighFace16 h p z g b1
    · intro b0 b1; exact directEvenHighFace8 h z g b0 b1
    · intro b0; exact directEvenHighFace11 h p b0
    · intro b0 _ _; exact directEvenHighFace12 h p b0
    · intro b0 _ _; exact directEvenHighFace17 h p z b0
    · intro b0 _; exact directEvenHighFace14 h p z b0

private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact107 h; have f1 := fact108 h; have f2 := fact109 h; have f3 := fact110 h
  have f4 := fact111 h; have f5 := fact112 h; have f6 := fact113 h; have f7 := fact114 b0
  have f8 := fact115 g; have f9 := fact116 p; have f10 := fact117 p; have f11 := fact118 p
  have f12 := fact119 p; have f13 := fact120 z; have f14 := fact121 z; have f15 := fact122 z
  have f16 := fact123 z; have f17 := fact124 z; have f18 := fact125 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 0)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact126 b1
  have f4 := fact127 b2; have f5 := fact128 g; have f6 := fact119 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 0)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true)
    (b2 : 1≤height r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact129 b0
  have f4 := fact130 b1; have f5 := fact131 b2; have f6 := fact128 g; have f7 := fact119 p
  have f8 := fact120 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact113 h; have f3 := fact132 b0
  have f4 := fact117 p; have f5 := fact119 p; have f6 := fact120 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact133 h; have f1 := fact110 h; have f2 := fact114 b0; have f3 := fact134 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤0)
    (b1 : 0≤horizontal r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact113 h; have f2 := fact135 b0; have f3 := fact126 b1
  have f4 := fact134 g; have f5 := fact119 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact113 h; have f3 := fact130 b1
  have f4 := fact117 p; have f5 := fact119 p; have f6 := fact120 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2) : False := by
  have f0 := fact107 h; have f1 := fact109 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact136 g; have f6 := fact123 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 0≤horizontal r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact126 b1
  have f4 := fact136 g; have f5 := fact119 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace9 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact110 h; have f1 := fact137 h; have f2 := fact130 b1; have f3 := fact136 g
  have f4 := fact119 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directOddLowFace10 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  have f0 := fact137 h; have f1 := fact132 b0; have f2 := fact138 b1; have f3 := fact136 g
  have f4 := fact119 p; have f5 := fact122 z; have f6 := fact123 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace11 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact107 h; have f1 := fact108 h; have f2 := fact139 h; have f3 := fact109 h
  have f4 := fact140 h; have f5 := fact111 h; have f6 := fact113 h; have f7 := fact141 h
  have f8 := fact114 b0; have f9 := fact142 g; have f10 := fact143 g; have f11 := fact119 p
  have f12 := fact122 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace12 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 1)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 3)
    (b0 : height r 1 true≤0)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact110 h; have f2 := fact112 h; have f3 := fact113 h
  have f4 := fact141 h; have f5 := fact135 b0; have f6 := fact126 b1; have f7 := fact127 b2
  have f8 := fact143 g; have f9 := fact119 p; have f10 := fact120 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLowFace13 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact109 h; have f1 := fact113 h; have f2 := fact114 b0; have f3 := fact144 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddLowFace14 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0) : False := by
  have f0 := fact107 h; have f1 := fact109 h; have f2 := fact111 h; have f3 := fact112 h
  have f4 := fact113 h; have f5 := fact128 g; have f6 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace15 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 0)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact130 b1
  have f4 := fact128 g; have f5 := fact144 p; have f6 := fact145 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace16 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact113 h; have f3 := fact132 b0
  have f4 := fact145 p; have f5 := fact123 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace17 {r : Register}
    (h : Frame false r 1 true 0)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤0) : False := by
  have f0 := fact107 h; have f1 := fact109 h; have f2 := fact111 h; have f3 := fact113 h
  have f4 := fact135 b0; have f5 := fact134 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace18 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 1)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact113 h; have f2 := fact129 b0; have f3 := fact130 b1
  have f4 := fact134 g; have f5 := fact145 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace19 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact130 b1
  have f4 := fact136 g; have f5 := fact145 p; have f6 := fact123 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace20 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (g : Outside false r 1 true 0 3 2)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  have f0 := fact137 h; have f1 := fact132 b0; have f2 := fact138 b1; have f3 := fact136 g
  have f4 := fact145 p; have f5 := fact122 z; have f6 := fact123 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace21 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : height r 1 true≤0) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact135 b0
  have f4 := fact146 p; have f5 := fact147 p; have f6 := fact148 p; have f7 := fact145 p
  have f8 := fact120 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace22 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (z : Inside false r 1 true 0 4)
    (b0 : height r 1 true≤1) : False := by
  have f0 := fact109 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact129 b0
  have f4 := fact149 p; have f5 := fact148 p; have f6 := fact145 p; have f7 := fact120 z
  have f8 := fact122 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace23 {r : Register}
    (h : Frame false r 1 true 0)
    (p : Inside false r 1 true 0 2)
    (g : Outside false r 1 true 0 3 3)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact108 h; have f1 := fact109 h; have f2 := fact113 h; have f3 := fact132 b0
  have f4 := fact150 g; have f5 := fact145 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddLowFace0 h p z g b0
    · intro _ b1 b2; exact directOddLowFace1 h p g b1 b2
    · intro b0 b1 b2; exact directOddLowFace2 h p z g b0 b1 b2
    · intro b0 _; exact directOddLowFace3 h p z b0
    · intro b0; exact directOddLowFace4 h g b0
    · intro b0 b1 _; exact directOddLowFace5 h p g b0 b1
    · intro _ b1 _; exact directOddLowFace6 h p z b1
    · intro b0 _; exact directOddLowFace3 h p z b0
    · intro _; exact directOddLowFace7 h z g
    · intro _ b1 _; exact directOddLowFace8 h p g b1
    · intro _ b1 _; exact directOddLowFace9 h p g b1
    · intro b0 b1; exact directOddLowFace10 h p z g b0 b1
    · intro b0; exact directOddLowFace11 h p z g b0
    · intro b0 b1 b2; exact directOddLowFace12 h p z g b0 b1 b2
    · intro _ b1 _; exact directOddLowFace6 h p z b1
    · intro b0 _; exact directOddLowFace3 h p z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddLowFace13 h p b0
    · intro _ _ _; exact directOddLowFace14 h p g
    · intro _ b1 _; exact directOddLowFace15 h p g b1
    · intro b0 _; exact directOddLowFace16 h p z b0
    · intro b0; exact directOddLowFace4 h g b0
    · intro b0 _ _; exact directOddLowFace17 h g b0
    · intro b0 b1 _; exact directOddLowFace18 h p g b0 b1
    · intro b0 _; exact directOddLowFace16 h p z b0
    · intro b0; exact directOddLowFace13 h p b0
    · intro _ _ _; exact directOddLowFace7 h z g
    · intro _ b1 _; exact directOddLowFace19 h p z g b1
    · intro b0 b1; exact directOddLowFace20 h p z g b0 b1
    · intro b0; exact directOddLowFace13 h p b0
    · intro b0 _ _; exact directOddLowFace21 h p z b0
    · intro b0 _ _; exact directOddLowFace22 h p z b0
    · intro b0 _; exact directOddLowFace23 h p g b0

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (z : Inside false r 1 true 1 4)
    (g : Outside false r 1 true 1 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact151 h; have f1 := fact152 h; have f2 := fact153 h; have f3 := fact154 h
  have f4 := fact155 h; have f5 := fact156 h; have f6 := fact157 h; have f7 := fact158 h
  have f8 := fact159 h; have f9 := fact114 b0; have f10 := fact160 g; have f11 := fact161 p
  have f12 := fact162 p; have f13 := fact163 p; have f14 := fact164 p; have f15 := fact165 p
  have f16 := fact166 p; have f17 := fact167 z; have f18 := fact168 z; have f19 := fact169 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 0)
    (b2 : 0≤height r 1 true) : False := by
  have f0 := fact151 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact170 h; have f6 := fact127 b2; have f7 := fact171 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact152 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact155 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact130 b1; have f7 := fact166 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame false r 1 true 1)
    (z : Inside false r 1 true 1 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact153 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact132 b0; have f7 := fact172 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact152 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact114 b0; have f6 := fact173 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤0) : False := by
  have f0 := fact151 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact135 b0; have f6 := fact173 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (g : Outside false r 1 true 1 3 1)
    (b0 : height r 1 true≤1) : False := by
  have f0 := fact151 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact129 b0; have f7 := fact173 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace7 {r : Register}
    (h : Frame false r 1 true 1)
    (z : Inside false r 1 true 1 4)
    (g : Outside false r 1 true 1 3 2) : False := by
  have f0 := fact151 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact156 h
  have f4 := fact157 h; have f5 := fact158 h; have f6 := fact170 h; have f7 := fact174 g
  have f8 := fact168 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddMiddleFace8 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (g : Outside false r 1 true 1 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact153 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact175 h; have f6 := fact114 b0; have f7 := fact176 g
  have f8 := fact177 g; have f9 := fact166 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddMiddleFace9 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 1)
    (b1 : 0≤horizontal r 1 true)
    (b2 : 0≤height r 1 true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := h.regular.scaleParity
  have bd8 := gap h 3 3 0 0
  have bd9 := b1
  have bd10 := b2
  have bd11 := p 1 0
  have bd12 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace10 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (b0 : height r 1 true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := p 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace11 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (g : Outside false r 1 true 1 3 0) : False := by
  have f0 := fact151 h; have f1 := fact153 h; have f2 := fact154 h; have f3 := fact157 h
  have f4 := fact158 h; have f5 := fact170 h; have f6 := fact171 g; have f7 := fact178 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace12 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact153 h; have f1 := fact156 h; have f2 := fact157 h; have f3 := fact130 b1
  have f4 := fact179 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directOddMiddleFace13 {r : Register}
    (h : Frame false r 1 true 1)
    (p : Inside false r 1 true 1 2)
    (z : Inside false r 1 true 1 4)
    (b0 : height r 1 true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 1
  have bd9 := p 1 0
  have bd10 := p 2 0
  have bd11 := p 3 0
  have bd12 := z 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddMiddleFace0 h p z g b0
    · intro _ _ b2; exact directOddMiddleFace1 h g b2
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace4 h g b0
    · intro b0 _ _; exact directOddMiddleFace5 h g b0
    · intro b0 _ _; exact directOddMiddleFace6 h g b0
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro _; exact directOddMiddleFace7 h z g
    · intro _ _ _; exact directOddMiddleFace7 h z g
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace8 h p g b0
    · intro _ b1 b2; exact directOddMiddleFace9 h p b1 b2
    · intro _ b1 _; exact directOddMiddleFace2 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro _ _ _; exact directOddMiddleFace11 h p g
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro b0 _ _; exact directOddMiddleFace5 h g b0
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro _ _ _; exact directOddMiddleFace7 h z g
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0
    · intro b0; exact directOddMiddleFace10 h p b0
    · intro b0 _ _; exact directOddMiddleFace13 h p z b0
    · intro _ b1 _; exact directOddMiddleFace12 h p b1
    · intro b0 _; exact directOddMiddleFace3 h z b0

private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 0)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact180 h; have f1 := fact181 h; have f2 := fact182 h; have f3 := fact183 h
  have f4 := fact184 h; have f5 := fact185 h; have f6 := fact186 h; have f7 := fact187 h
  have f8 := fact188 h; have f9 := fact114 b0; have f10 := fact189 g; have f11 := fact190 p
  have f12 := fact191 p; have f13 := fact192 p; have f14 := fact193 p; have f15 := fact194 p
  have f16 := fact195 z; have f17 := fact196 z; have f18 := fact197 z; have f19 := fact198 z
  have f20 := fact199 z; have f21 := fact200 z; have f22 := fact201 z; have f23 := fact202 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (b1 : 0≤horizontal r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact185 h; have f2 := fact126 b1; have f3 := fact194 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0)
    (b1 : 2*r.T≤horizontal r 1 true)
    (b2 : 1≤height r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact185 h; have f2 := fact203 h; have f3 := fact130 b1
  have f4 := fact131 b2; have f5 := fact204 g; have f6 := fact205 p; have f7 := fact194 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 0)
    (b0 : 4*r.T≤horizontal r 1 true)
    (b1 : 2≤height r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact183 h; have f2 := fact185 h; have f3 := fact132 b0
  have f4 := fact138 b1; have f5 := fact204 g; have f6 := fact205 p; have f7 := fact194 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 1)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact114 b0; have f3 := fact208 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (g : Outside false r 1 true 2 3 1)
    (b0 : height r 1 true≤1) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact129 b0; have f5 := fact208 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (z : Inside false r 1 true 2 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact183 h; have f3 := fact185 h
  have f4 := fact186 h; have f5 := fact132 b0; have f6 := fact209 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact203 h; have f5 := fact210 g; have f6 := fact201 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace8 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (g : Outside false r 1 true 2 3 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact207 h; have f1 := fact188 h; have f2 := fact130 b1; have f3 := fact210 g
  have f4 := fact194 p; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directOddHighFace9 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact207 h; have f1 := fact211 h; have f2 := fact188 h; have f3 := fact132 b0
  have f4 := fact210 g; have f5 := fact194 p; have f6 := fact201 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace10 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 3)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact183 h; have f3 := fact184 h
  have f4 := fact185 h; have f5 := fact186 h; have f6 := fact203 h; have f7 := fact187 h
  have f8 := fact188 h; have f9 := fact212 h; have f10 := fact213 h; have f11 := fact114 b0
  have f12 := fact214 g; have f13 := fact215 g; have f14 := fact216 g; have f15 := fact190 p
  have f16 := fact191 p; have f17 := fact192 p; have f18 := fact193 p; have f19 := fact194 p
  have f20 := fact195 z; have f21 := fact217 z; have f22 := fact200 z; have f23 := fact201 z
  have f24 := fact202 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24
  all_goals omega

private theorem directOddHighFace11 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 1)
    (z : Inside false r 1 true 2 4)
    (b0 : height r 1 true≤1)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact181 h; have f2 := fact182 h; have f3 := fact185 h
  have f4 := fact186 h; have f5 := fact129 b0; have f6 := fact130 b1; have f7 := fact194 p
  have f8 := fact195 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddHighFace12 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b0 : height r 1 true≤ -1) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact114 b0; have f5 := fact218 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace13 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b0 : height r 1 true≤0) : False := by
  have f0 := fact180 h; have f1 := fact182 h; have f2 := fact185 h; have f3 := fact186 h
  have f4 := fact135 b0; have f5 := fact218 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace14 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (b1 : 2*r.T≤horizontal r 1 true) : False := by
  have f0 := fact206 h; have f1 := fact130 b1; have f2 := fact219 p; clear * - f0 f1 f2
  all_goals omega

private theorem directOddHighFace15 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 0)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact206 h; have f1 := fact188 h; have f2 := fact132 b0; have f3 := fact204 g
  have f4 := fact219 p; have f5 := fact195 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace16 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact180 h; have f1 := fact183 h; have f2 := fact185 h; have f3 := fact132 b0
  have f4 := fact219 p; have f5 := fact201 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace17 {r : Register}
    (h : Frame false r 1 true 2)
    (p : Inside false r 1 true 2 2)
    (z : Inside false r 1 true 2 4)
    (g : Outside false r 1 true 2 3 2)
    (b0 : 4*r.T≤horizontal r 1 true) : False := by
  have f0 := fact207 h; have f1 := fact188 h; have f2 := fact132 b0; have f3 := fact210 g
  have f4 := fact219 p; have f5 := fact201 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    let P : ℕ → Prop := (fun i => (shape false r 1 i).contains r true 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r 1 true<2*r.T*(height r 1 true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddHighFace0 h p z g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro _ b1 b2; exact directOddHighFace2 h p g b1 b2
    · intro b0 b1; exact directOddHighFace3 h p g b0 b1
    · intro b0; exact directOddHighFace4 h g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro b0 _ _; exact directOddHighFace5 h g b0
    · intro b0 _; exact directOddHighFace6 h z b0
    · intro _; exact directOddHighFace7 h z g
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro _ b1 _; exact directOddHighFace8 h p g b1
    · intro b0 _; exact directOddHighFace9 h p z g b0
    · intro b0; exact directOddHighFace10 h p z g b0
    · intro _ b1 _; exact directOddHighFace1 h p b1
    · intro b0 b1 _; exact directOddHighFace11 h p z b0 b1
    · intro b0 _; exact directOddHighFace6 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace15 h p z g b0
    · intro b0; exact directOddHighFace4 h g b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace16 h p z b0
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace17 h p z g b0
    · intro b0; exact directOddHighFace12 h p b0
    · intro b0 _ _; exact directOddHighFace13 h p b0
    · intro _ b1 _; exact directOddHighFace14 h p b1
    · intro b0 _; exact directOddHighFace16 h p z b0

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 0) : False := by
  have f0 := fact220 h; have f1 := fact221 h; have f2 := fact222 h; have f3 := fact223 h
  have f4 := fact224 h; have f5 := fact225 h; have f6 := fact226 h; have f7 := fact227 h
  have f8 := fact228 h; have f9 := fact229 g; have f10 := fact230 p; have f11 := fact231 p
  have f12 := fact232 z; have f13 := fact233 z; have f14 := fact234 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 0≤horizontal r (-1) false)
    (b2 : 0≤height r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact225 h; have f2 := fact227 h; have f3 := fact235 b1
  have f4 := fact236 b2; have f5 := fact237 g; have f6 := fact231 p; have f7 := fact238 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) false)
    (b2 : 1≤height r (-1) false) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact239 h; have f3 := fact226 h
  have f4 := fact240 b1; have f5 := fact241 b2; have f6 := fact237 g; have f7 := fact231 p
  have f8 := fact238 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact239 h; have f3 := fact226 h
  have f4 := fact242 b0; have f5 := fact243 b1; have f6 := fact237 g; have f7 := fact231 p
  have f8 := fact238 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact220 h; have f1 := fact239 h; have f2 := fact226 h; have f3 := fact228 h
  have f4 := fact244 b0; have f5 := fact245 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact222 h; have f2 := fact226 h; have f3 := fact228 h
  have f4 := fact235 b1; have f5 := fact231 p; have f6 := fact246 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact224 h; have f3 := fact226 h
  have f4 := fact228 h; have f5 := fact240 b1; have f6 := fact246 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (z : Inside false r (-1) false 0 4)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact222 h; have f1 := fact224 h; have f2 := fact228 h; have f3 := fact242 b0
  have f4 := fact243 b1; have f5 := fact231 p; have f6 := fact247 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace8 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Outside false r (-1) false 0 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact224 h; have f3 := fact226 h
  have f4 := fact228 h; have f5 := fact248 h; have f6 := fact244 b0; have f7 := fact249 g
  have f8 := fact250 g; have f9 := fact231 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenLowFace9 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3) : False := by
  have f0 := fact221 h; have f1 := fact224 h; have f2 := fact226 h; have f3 := fact227 h
  have f4 := fact228 h; have f5 := fact251 g; have f6 := fact233 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace10 {r : Register}
    (h : Frame false r (-1) false 0)
    (g : Outside false r (-1) false 0 3 3)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact252 h; have f1 := fact240 b1; have f2 := fact251 g; clear * - f0 f1 f2
  all_goals omega

private theorem reverseEvenLowFace11 {r : Register}
    (h : Frame false r (-1) false 0)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact252 h; have f1 := fact242 b0; have f2 := fact251 g; have f3 := fact233 z
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenLowFace12 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact224 h; have f1 := fact228 h; have f2 := fact244 b0; have f3 := fact253 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenLowFace13 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact225 h; have f2 := fact227 h; have f3 := fact235 b1
  have f4 := fact237 g; have f5 := fact253 p; have f6 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace14 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) false)
    (b2 : 1≤height r (-1) false) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact239 h; have f3 := fact226 h
  have f4 := fact240 b1; have f5 := fact241 b2; have f6 := fact237 g; have f7 := fact254 p
  have f8 := fact255 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace15 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Outside false r (-1) false 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact221 h; have f1 := fact222 h; have f2 := fact239 h; have f3 := fact226 h
  have f4 := fact242 b0; have f5 := fact243 b1; have f6 := fact237 g; have f7 := fact254 p
  have f8 := fact255 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenLowFace16 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b0 : height r (-1) false≤0) : False := by
  have f0 := fact221 h; have f1 := fact224 h; have f2 := fact239 h; have f3 := fact226 h
  have f4 := fact227 h; have f5 := fact228 h; have f6 := fact256 b0; have f7 := fact257 p
  have f8 := fact258 p; have f9 := fact254 p; have f10 := fact255 p; have f11 := fact259 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenLowFace17 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact222 h; have f2 := fact225 h; have f3 := fact240 b1
  have f4 := fact254 p; have f5 := fact233 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLowFace18 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact222 h; have f2 := fact226 h; have f3 := fact228 h
  have f4 := fact242 b0; have f5 := fact254 p; have f6 := fact233 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace19 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (z : Inside false r (-1) false 0 4)
    (g : Outside false r (-1) false 0 3 3)
    (b0 : height r (-1) false≤0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact220 h; have f1 := fact225 h; have f2 := fact227 h; have f3 := fact256 b0
  have f4 := fact235 b1; have f5 := fact251 g; have f6 := fact254 p; have f7 := fact259 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenLowFace0 h p z g
    · intro _ b1 b2; exact reverseEvenLowFace1 h p g b1 b2
    · intro _ b1 b2; exact reverseEvenLowFace2 h p g b1 b2
    · intro b0 b1; exact reverseEvenLowFace3 h p g b0 b1
    · intro b0; exact reverseEvenLowFace4 h g b0
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace6 h z b1
    · intro b0 b1; exact reverseEvenLowFace7 h p z b0 b1
    · intro b0; exact reverseEvenLowFace8 h p g b0
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace6 h z b1
    · intro b0 b1; exact reverseEvenLowFace7 h p z b0 b1
    · intro _; exact reverseEvenLowFace9 h z g
    · intro _ b1 _; exact reverseEvenLowFace5 h p z b1
    · intro _ b1 _; exact reverseEvenLowFace10 h g b1
    · intro b0 _; exact reverseEvenLowFace11 h z g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro _ b1 _; exact reverseEvenLowFace13 h p g b1
    · intro _ b1 b2; exact reverseEvenLowFace14 h p g b1 b2
    · intro b0 b1; exact reverseEvenLowFace15 h p g b0 b1
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 _ _; exact reverseEvenLowFace16 h p z b0
    · intro _ b1 _; exact reverseEvenLowFace17 h p z b1
    · intro b0 _; exact reverseEvenLowFace18 h p z b0
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 _ _; exact reverseEvenLowFace16 h p z b0
    · intro _ b1 _; exact reverseEvenLowFace17 h p z b1
    · intro b0 _; exact reverseEvenLowFace18 h p z b0
    · intro b0; exact reverseEvenLowFace12 h p b0
    · intro b0 b1 _; exact reverseEvenLowFace19 h p z g b0 b1
    · intro _ b1 _; exact reverseEvenLowFace10 h g b1
    · intro b0 _; exact reverseEvenLowFace11 h z g b0

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 0)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact260 h; have f1 := fact261 h; have f2 := fact262 h; have f3 := fact263 h
  have f4 := fact264 h; have f5 := fact265 h; have f6 := fact266 h; have f7 := fact267 h
  have f8 := fact268 h; have f9 := fact244 b0; have f10 := fact269 g; have f11 := fact270 p
  have f12 := fact271 p; have f13 := fact272 p; have f14 := fact273 p; have f15 := fact274 p
  have f16 := fact275 p; have f17 := fact276 p; have f18 := fact277 z; have f19 := fact278 z
  have f20 := fact279 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact261 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact264 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact235 b1; have f7 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact261 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact264 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact240 b1; have f7 := fact280 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact267 h
  have f4 := fact242 b0; have f5 := fact243 b1; have f6 := fact281 p; have f7 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (g : Outside false r (-1) false 1 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact261 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact244 b0; have f6 := fact282 g; have f7 := fact275 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact260 h; have f1 := fact283 h; have f2 := fact261 h; have f3 := fact262 h
  have f4 := fact263 h; have f5 := fact265 h; have f6 := fact266 h; have f7 := fact267 h
  have f8 := fact284 h; have f9 := fact244 b0; have f10 := fact285 g; have f11 := fact286 g
  have f12 := fact287 g; have f13 := fact275 p; have f14 := fact277 z; have f15 := fact279 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (g : Outside false r (-1) false 1 3 3) : False := by
  have f0 := fact260 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact265 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact288 h; have f7 := fact289 g
  have f8 := fact278 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenMiddleFace7 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0) : False := by
  have f0 := fact260 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact288 h; have f6 := fact290 g; have f7 := fact291 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace8 {r : Register}
    (h : Frame false r (-1) false 1)
    (g : Outside false r (-1) false 1 3 0)
    (b2 : 0≤height r (-1) false) : False := by
  have f0 := fact261 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact266 h
  have f4 := fact267 h; have f5 := fact288 h; have f6 := fact236 b2; have f7 := fact290 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace9 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (g : Outside false r (-1) false 1 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact267 h
  have f4 := fact268 h; have f5 := fact242 b0; have f6 := fact243 b1; have f7 := fact290 g
  have f8 := fact292 p; have f9 := fact293 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseEvenMiddleFace10 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (z : Inside false r (-1) false 1 4)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact260 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact265 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact288 h; have f7 := fact244 b0
  have f8 := fact294 p; have f9 := fact292 p; have f10 := fact293 p; have f11 := fact295 p
  have f12 := fact296 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenMiddleFace11 {r : Register}
    (h : Frame false r (-1) false 1)
    (p : Inside false r (-1) false 1 2)
    (z : Inside false r (-1) false 1 4)
    (b0 : height r (-1) false≤0) : False := by
  have f0 := fact260 h; have f1 := fact262 h; have f2 := fact263 h; have f3 := fact265 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact288 h; have f7 := fact256 b0
  have f8 := fact297 p; have f9 := fact292 p; have f10 := fact293 p; have f11 := fact295 p
  have f12 := fact296 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenMiddleFace12 {r : Register}
    (h : Frame false r (-1) false 1)
    (z : Inside false r (-1) false 1 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact262 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact266 h; have f5 := fact267 h; have f6 := fact242 b0; have f7 := fact280 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenMiddleFace0 h p z g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro b0; exact reverseEvenMiddleFace4 h p g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro b0; exact reverseEvenMiddleFace5 h p z g b0
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
    · intro _; exact reverseEvenMiddleFace6 h z g
    · intro _ b1 _; exact reverseEvenMiddleFace1 h p b1
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace3 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenMiddleFace7 h p g
    · intro _ _ b2; exact reverseEvenMiddleFace8 h g b2
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 b1; exact reverseEvenMiddleFace9 h p g b0 b1
    · intro b0; exact reverseEvenMiddleFace10 h p z b0
    · intro b0 _ _; exact reverseEvenMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0
    · intro b0; exact reverseEvenMiddleFace10 h p z b0
    · intro b0 _ _; exact reverseEvenMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0
    · intro _; exact reverseEvenMiddleFace6 h z g
    · intro _ _ _; exact reverseEvenMiddleFace6 h z g
    · intro _ b1 _; exact reverseEvenMiddleFace2 h z b1
    · intro b0 _; exact reverseEvenMiddleFace12 h z b0

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact300 h; have f3 := fact301 h
  have f4 := fact302 h; have f5 := fact303 h; have f6 := fact244 b0; have f7 := fact304 g
  have f8 := fact305 p; have f9 := fact306 p; have f10 := fact307 p; have f11 := fact308 p
  have f12 := fact309 p; have f13 := fact310 p; have f14 := fact311 p; have f15 := fact312 z
  have f16 := fact313 z; have f17 := fact314 z; have f18 := fact315 z; have f19 := fact316 z
  have f20 := fact317 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact301 h; have f3 := fact235 b1
  have f4 := fact318 p; have f5 := fact310 p; have f6 := fact312 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact301 h; have f3 := fact240 b1
  have f4 := fact318 p; have f5 := fact310 p; have f6 := fact312 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact319 h; have f1 := fact302 h; have f2 := fact320 h; have f3 := fact242 b0
  have f4 := fact243 b1; have f5 := fact321 g; have f6 := fact318 p; have f7 := fact310 p
  have f8 := fact311 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 1)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact298 h; have f1 := fact322 h; have f2 := fact301 h; have f3 := fact323 h
  have f4 := fact244 b0; have f5 := fact324 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact301 h; have f3 := fact242 b0
  have f4 := fact318 p; have f5 := fact310 p; have f6 := fact312 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 1)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact298 h; have f1 := fact322 h; have f2 := fact299 h; have f3 := fact300 h
  have f4 := fact301 h; have f5 := fact323 h; have f6 := fact303 h; have f7 := fact325 h
  have f8 := fact244 b0; have f9 := fact326 g; have f10 := fact327 g; have f11 := fact310 p
  have f12 := fact314 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenHighFace7 {r : Register}
    (h : Frame false r (-1) false 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3) : False := by
  have f0 := fact298 h; have f1 := fact322 h; have f2 := fact301 h; have f3 := fact323 h
  have f4 := fact302 h; have f5 := fact328 g; have f6 := fact316 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace8 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 3)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact329 h; have f1 := fact240 b1; have f2 := fact328 g; clear * - f0 f1 f2
  all_goals omega

private theorem reverseEvenHighFace9 {r : Register}
    (h : Frame false r (-1) false 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact329 h; have f1 := fact242 b0; have f2 := fact328 g; have f3 := fact316 z
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenHighFace10 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0) : False := by
  have f0 := fact298 h; have f1 := fact322 h; have f2 := fact301 h; have f3 := fact323 h
  have f4 := fact302 h; have f5 := fact321 g; have f6 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace11 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 0)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact301 h; have f2 := fact302 h; have f3 := fact235 b1
  have f4 := fact321 g; have f5 := fact330 p; have f6 := fact331 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace12 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b1 : 2*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact301 h; have f3 := fact240 b1
  have f4 := fact331 p; have f5 := fact316 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenHighFace13 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) false)
    (b1 : 2≤height r (-1) false) : False := by
  have f0 := fact319 h; have f1 := fact302 h; have f2 := fact320 h; have f3 := fact242 b0
  have f4 := fact243 b1; have f5 := fact321 g; have f6 := fact331 p; have f7 := fact332 p
  have f8 := fact314 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace14 {r : Register}
    (h : Frame false r (-1) false 2)
    (g : Outside false r (-1) false 2 3 1)
    (b0 : height r (-1) false≤0) : False := by
  have f0 := fact298 h; have f1 := fact322 h; have f2 := fact301 h; have f3 := fact323 h
  have f4 := fact256 b0; have f5 := fact324 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenHighFace15 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b0 : 4*r.T≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact299 h; have f2 := fact301 h; have f3 := fact242 b0
  have f4 := fact331 p; have f5 := fact312 z; have f6 := fact314 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace16 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (g : Outside false r (-1) false 2 3 2)
    (b0 : height r (-1) false≤ -1) : False := by
  have f0 := fact298 h; have f1 := fact301 h; have f2 := fact302 h; have f3 := fact244 b0
  have f4 := fact333 g; have f5 := fact334 p; have f6 := fact331 p; have f7 := fact332 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHighFace17 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (b0 : height r (-1) false≤0) : False := by
  have f0 := fact298 h; have f1 := fact301 h; have f2 := fact302 h; have f3 := fact256 b0
  have f4 := fact335 p; have f5 := fact336 p; have f6 := fact331 p; have f7 := fact332 p
  have f8 := fact312 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace18 {r : Register}
    (h : Frame false r (-1) false 2)
    (p : Inside false r (-1) false 2 2)
    (z : Inside false r (-1) false 2 4)
    (g : Outside false r (-1) false 2 3 3)
    (b1 : 0≤horizontal r (-1) false) : False := by
  have f0 := fact298 h; have f1 := fact301 h; have f2 := fact302 h; have f3 := fact235 b1
  have f4 := fact328 g; have f5 := fact331 p; have f6 := fact312 z; have f7 := fact314 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r false 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) false<2*r.T*(height r (-1) false) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseEvenHighFace0 h p z g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 b1; exact reverseEvenHighFace3 h p g b0 b1
    · intro b0; exact reverseEvenHighFace4 h g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 _; exact reverseEvenHighFace5 h p z b0
    · intro b0; exact reverseEvenHighFace6 h p z g b0
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace2 h p z b1
    · intro b0 _; exact reverseEvenHighFace5 h p z b0
    · intro _; exact reverseEvenHighFace7 h z g
    · intro _ b1 _; exact reverseEvenHighFace1 h p z b1
    · intro _ b1 _; exact reverseEvenHighFace8 h g b1
    · intro b0 _; exact reverseEvenHighFace9 h z g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseEvenHighFace10 h p g
    · intro _ b1 _; exact reverseEvenHighFace11 h p g b1
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 b1; exact reverseEvenHighFace13 h p z g b0 b1
    · intro b0; exact reverseEvenHighFace4 h g b0
    · intro b0 _ _; exact reverseEvenHighFace14 h g b0
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 _; exact reverseEvenHighFace15 h p z b0
    · intro b0; exact reverseEvenHighFace16 h p g b0
    · intro b0 _ _; exact reverseEvenHighFace17 h p z b0
    · intro _ b1 _; exact reverseEvenHighFace12 h p z b1
    · intro b0 _; exact reverseEvenHighFace15 h p z b0
    · intro _; exact reverseEvenHighFace7 h z g
    · intro _ b1 _; exact reverseEvenHighFace18 h p z g b1
    · intro _ b1 _; exact reverseEvenHighFace8 h g b1
    · intro b0 _; exact reverseEvenHighFace9 h z g b0

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 0) : False := by
  have f0 := fact337 h; have f1 := fact338 h; have f2 := fact339 h; have f3 := fact340 h
  have f4 := fact341 h; have f5 := fact342 h; have f6 := fact343 h; have f7 := fact344 g
  have f8 := fact345 p; have f9 := fact346 p; have f10 := fact347 z; have f11 := fact348 z
  have f12 := fact349 z; have f13 := fact350 z; have f14 := fact351 z; have f15 := fact352 z
  have f16 := fact353 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact343 h; have f3 := fact354 b1
  have f4 := fact355 p; have f5 := fact346 p; have f6 := fact356 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact357 h
  have f4 := fact358 b1; have f5 := fact359 b2; have f6 := fact360 g; have f7 := fact346 p
  have f8 := fact361 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact343 h; have f3 := fact362 b0
  have f4 := fact355 p; have f5 := fact346 p; have f6 := fact356 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact337 h; have f1 := fact339 h; have f2 := fact341 h; have f3 := fact343 h
  have f4 := fact363 b0; have f5 := fact364 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact343 h; have f3 := fact358 b1
  have f4 := fact355 p; have f5 := fact346 p; have f6 := fact356 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact337 h; have f1 := fact338 h; have f2 := fact339 h; have f3 := fact340 h
  have f4 := fact341 h; have f5 := fact342 h; have f6 := fact343 h; have f7 := fact365 h
  have f8 := fact366 h; have f9 := fact363 b0; have f10 := fact367 g; have f11 := fact368 g
  have f12 := fact369 p; have f13 := fact345 p; have f14 := fact346 p; have f15 := fact356 z
  have f16 := fact350 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 3) : False := by
  have f0 := fact337 h; have f1 := fact339 h; have f2 := fact341 h; have f3 := fact342 h
  have f4 := fact343 h; have f5 := fact370 g; have f6 := fact350 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0) : False := by
  have f0 := fact337 h; have f1 := fact339 h; have f2 := fact341 h; have f3 := fact342 h
  have f4 := fact343 h; have f5 := fact360 g; have f6 := fact371 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact354 b1
  have f4 := fact360 g; have f5 := fact371 p; have f6 := fact372 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace10 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact358 b1
  have f4 := fact359 b2; have f5 := fact360 g; have f6 := fact372 p; have f7 := fact373 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace11 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (g : Outside false r (-1) true 0 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  have f0 := fact374 h; have f1 := fact375 h; have f2 := fact376 h; have f3 := fact342 h
  have f4 := fact357 h; have f5 := fact362 b0; have f6 := fact377 b1; have f7 := fact360 g
  have f8 := fact378 p; have f9 := fact372 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddLowFace12 {r : Register}
    (h : Frame false r (-1) true 0)
    (g : Outside false r (-1) true 0 3 1)
    (b0 : height r (-1) true≤0) : False := by
  have f0 := fact337 h; have f1 := fact339 h; have f2 := fact341 h; have f3 := fact343 h
  have f4 := fact379 b0; have f5 := fact364 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace13 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact343 h; have f3 := fact358 b1
  have f4 := fact372 p; have f5 := fact350 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace14 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact338 h; have f1 := fact339 h; have f2 := fact343 h; have f3 := fact362 b0
  have f4 := fact372 p; have f5 := fact350 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace15 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact363 b0
  have f4 := fact380 p; have f5 := fact372 p; have f6 := fact373 p; have f7 := fact356 z
  have f8 := fact348 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLowFace16 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (b0 : height r (-1) true≤0) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact379 b0
  have f4 := fact381 p; have f5 := fact373 p; have f6 := fact356 z; have f7 := fact348 z
  have f8 := fact349 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLowFace17 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 2)
    (z : Inside false r (-1) true 0 4)
    (g : Outside false r (-1) true 0 3 3)
    (b0 : height r (-1) true≤0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact339 h; have f1 := fact342 h; have f2 := fact343 h; have f3 := fact357 h
  have f4 := fact379 b0; have f5 := fact354 b1; have f6 := fact370 g; have f7 := fact372 p
  have f8 := fact356 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 0)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddLowFace0 h p z g
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 b2; exact reverseOddLowFace2 h p g b1 b2
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro b0; exact reverseOddLowFace4 h g b0
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro b0; exact reverseOddLowFace6 h p z g b0
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
    · intro _; exact reverseOddLowFace7 h z g
    · intro _ b1 _; exact reverseOddLowFace1 h p z b1
    · intro _ b1 _; exact reverseOddLowFace5 h p z b1
    · intro b0 _; exact reverseOddLowFace3 h p z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddLowFace8 h p g
    · intro _ b1 _; exact reverseOddLowFace9 h p g b1
    · intro _ b1 b2; exact reverseOddLowFace10 h p g b1 b2
    · intro b0 b1; exact reverseOddLowFace11 h p g b0 b1
    · intro b0; exact reverseOddLowFace4 h g b0
    · intro b0 _ _; exact reverseOddLowFace12 h g b0
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0
    · intro b0; exact reverseOddLowFace15 h p z b0
    · intro b0 _ _; exact reverseOddLowFace16 h p z b0
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0
    · intro _; exact reverseOddLowFace7 h z g
    · intro b0 b1 _; exact reverseOddLowFace17 h p z g b0 b1
    · intro _ b1 _; exact reverseOddLowFace13 h p z b1
    · intro b0 _; exact reverseOddLowFace14 h p z b0

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 0) : False := by
  have f0 := fact382 h; have f1 := fact383 h; have f2 := fact384 h; have f3 := fact385 h
  have f4 := fact386 h; have f5 := fact387 h; have f6 := fact388 h; have f7 := fact389 h
  have f8 := fact390 h; have f9 := fact391 g; have f10 := fact392 p; have f11 := fact393 p
  have f12 := fact394 p; have f13 := fact395 z; have f14 := fact396 z; have f15 := fact397 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact383 h; have f1 := fact384 h; have f2 := fact385 h; have f3 := fact386 h
  have f4 := fact388 h; have f5 := fact389 h; have f6 := fact354 b1; have f7 := fact394 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact383 h; have f1 := fact384 h; have f2 := fact385 h; have f3 := fact386 h
  have f4 := fact388 h; have f5 := fact389 h; have f6 := fact358 b1; have f7 := fact398 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact384 h; have f1 := fact385 h; have f2 := fact386 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact389 h; have f6 := fact362 b0; have f7 := fact398 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (g : Outside false r (-1) true 1 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := g 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact383 h; have f1 := fact384 h; have f2 := fact385 h; have f3 := fact386 h
  have f4 := fact387 h; have f5 := fact388 h; have f6 := fact389 h; have f7 := fact390 h
  have f8 := fact399 h; have f9 := fact400 h; have f10 := fact401 h; have f11 := fact363 b0
  have f12 := fact402 g; have f13 := fact403 g; have f14 := fact404 g; have f15 := fact392 p
  have f16 := fact394 p; have f17 := fact395 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 3) : False := by
  have f0 := fact382 h; have f1 := fact384 h; have f2 := fact385 h; have f3 := fact387 h
  have f4 := fact388 h; have f5 := fact389 h; have f6 := fact390 h; have f7 := fact405 g
  have f8 := fact396 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0) : False := by
  have f0 := fact382 h; have f1 := fact384 h; have f2 := fact385 h; have f3 := fact388 h
  have f4 := fact389 h; have f5 := fact390 h; have f6 := fact406 g; have f7 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace8 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b1 : 0≤horizontal r (-1) true)
    (b2 : 0≤height r (-1) true) : False := by
  have f0 := fact384 h; have f1 := fact387 h; have f2 := fact388 h; have f3 := fact390 h
  have f4 := fact354 b1; have f5 := fact408 b2; have f6 := fact406 g; have f7 := fact409 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace9 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  have f0 := fact384 h; have f1 := fact386 h; have f2 := fact387 h; have f3 := fact388 h
  have f4 := fact399 h; have f5 := fact358 b1; have f6 := fact359 b2; have f7 := fact406 g
  have f8 := fact409 p; have f9 := fact410 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddMiddleFace10 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (g : Outside false r (-1) true 1 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  have f0 := fact384 h; have f1 := fact386 h; have f2 := fact387 h; have f3 := fact388 h
  have f4 := fact362 b0; have f5 := fact377 b1; have f6 := fact406 g; have f7 := fact409 p
  have f8 := fact410 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddleFace11 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 3
  have bd9 := p 1 0
  have bd10 := p 2 0
  have bd11 := p 3 0
  have bd12 := z 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace12 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤ -1) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 2
  have bd9 := p 2 0
  have bd10 := p 3 0
  have bd11 := z 0 0
  have bd12 := z 1 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace13 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (b0 : height r (-1) true≤0) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := h.regular.oddSize
  have bd7 := b0
  have bd8 := p 0 3
  have bd9 := p 2 0
  have bd10 := p 3 0
  have bd11 := z 0 0
  have bd12 := z 1 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [height,horizontal,shape,block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
    oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace14 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (z : Inside false r (-1) true 1 4)
    (g : Outside false r (-1) true 1 3 3)
    (b0 : height r (-1) true≤0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact384 h; have f1 := fact387 h; have f2 := fact388 h; have f3 := fact390 h
  have f4 := fact379 b0; have f5 := fact354 b1; have f6 := fact405 g; have f7 := fact409 p
  have f8 := fact411 z; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 1)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddMiddleFace0 h p z g
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace4 h g b0
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace5 h p z g b0
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro _; exact reverseOddMiddleFace6 h z g
    · intro _ b1 _; exact reverseOddMiddleFace1 h p b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddMiddleFace7 h p g
    · intro _ b1 b2; exact reverseOddMiddleFace8 h p g b1 b2
    · intro _ b1 b2; exact reverseOddMiddleFace9 h p g b1 b2
    · intro b0 b1; exact reverseOddMiddleFace10 h p g b0 b1
    · intro b0; exact reverseOddMiddleFace4 h g b0
    · intro b0 _ _; exact reverseOddMiddleFace11 h p z b0
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro b0; exact reverseOddMiddleFace12 h p z b0
    · intro b0 _ _; exact reverseOddMiddleFace13 h p z b0
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0
    · intro _; exact reverseOddMiddleFace6 h z g
    · intro b0 b1 _; exact reverseOddMiddleFace14 h p z g b0 b1
    · intro _ b1 _; exact reverseOddMiddleFace2 h z b1
    · intro b0 _; exact reverseOddMiddleFace3 h z b0

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0) : False := by
  have f0 := fact412 h; have f1 := fact413 h; have f2 := fact414 h; have f3 := fact415 h
  have f4 := fact416 h; have f5 := fact417 h; have f6 := fact418 h; have f7 := fact419 h
  have f8 := fact420 h; have f9 := fact421 g; have f10 := fact422 g; have f11 := fact423 p
  have f12 := fact424 p; have f13 := fact425 p; have f14 := fact426 p; have f15 := fact427 z
  have f16 := fact428 z; have f17 := fact429 z; have f18 := fact430 z; have f19 := fact431 z
  have f20 := fact432 z; have f21 := fact433 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact417 h; have f2 := fact419 h; have f3 := fact354 b1
  have f4 := fact421 g; have f5 := fact425 p; have f6 := fact434 z; have f7 := fact429 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact417 h; have f2 := fact419 h; have f3 := fact358 b1
  have f4 := fact359 b2; have f5 := fact421 g; have f6 := fact426 p; have f7 := fact429 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact362 b0
  have f4 := fact421 g; have f5 := fact426 p; have f6 := fact434 z; have f7 := fact429 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 1)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact363 b0; have f5 := fact435 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (z : Inside false r (-1) true 2 4)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact354 b1
  have f4 := fact424 p; have f5 := fact425 p; have f6 := fact434 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (b1 : 2*r.T≤horizontal r (-1) true)
    (b2 : 1≤height r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact358 b1
  have f4 := fact359 b2; have f5 := fact424 p; have f6 := fact425 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (b0 : 4*r.T≤horizontal r (-1) true)
    (b1 : 2≤height r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact362 b0
  have f4 := fact377 b1; have f5 := fact424 p; have f6 := fact425 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Outside false r (-1) true 2 3 2)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact417 h
  have f4 := fact418 h; have f5 := fact436 h; have f6 := fact363 b0; have f7 := fact437 g
  have f8 := fact438 g; have f9 := fact425 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace9 {r : Register}
    (h : Frame false r (-1) true 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 3) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact419 h; have f5 := fact439 g; have f6 := fact430 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace10 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (b0 : height r (-1) true≤ -1) : False := by
  have f0 := fact413 h; have f1 := fact440 h; have f2 := fact414 h; have f3 := fact417 h
  have f4 := fact418 h; have f5 := fact363 b0; have f6 := fact441 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace11 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact417 h; have f2 := fact419 h; have f3 := fact354 b1
  have f4 := fact421 g; have f5 := fact441 p; have f6 := fact442 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace12 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 0)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact417 h; have f2 := fact419 h; have f3 := fact358 b1
  have f4 := fact421 g; have f5 := fact442 p; have f6 := fact434 z; have f7 := fact430 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace13 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b0 : 4*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact362 b0
  have f4 := fact442 p; have f5 := fact430 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace14 {r : Register}
    (h : Frame false r (-1) true 2)
    (g : Outside false r (-1) true 2 3 1)
    (b0 : height r (-1) true≤0) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact417 h; have f3 := fact418 h
  have f4 := fact379 b0; have f5 := fact435 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace15 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact358 b1
  have f4 := fact442 p; have f5 := fact430 z; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace16 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (b0 : height r (-1) true≤0) : False := by
  have f0 := fact413 h; have f1 := fact440 h; have f2 := fact414 h; have f3 := fact417 h
  have f4 := fact418 h; have f5 := fact419 h; have f6 := fact379 b0; have f7 := fact443 p
  have f8 := fact444 p; have f9 := fact442 p; have f10 := fact445 p; have f11 := fact434 z
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddHighFace17 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (g : Outside false r (-1) true 2 3 2)
    (b1 : 2*r.T≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact417 h; have f3 := fact358 b1
  have f4 := fact446 g; have f5 := fact442 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace18 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (z : Inside false r (-1) true 2 4)
    (g : Outside false r (-1) true 2 3 3)
    (b1 : 0≤horizontal r (-1) true) : False := by
  have f0 := fact413 h; have f1 := fact417 h; have f2 := fact419 h; have f3 := fact354 b1
  have f4 := fact439 g; have f5 := fact442 p; have f6 := fact430 z; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    let P : ℕ → Prop := (fun i => (shape false r (-1) i).contains r true 2)
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r (-1) true<2*r.T*(height r (-1) true) := by
  intro _ halves z ng
  have valid := AltParentSharedBounds.valid h (by decide)
  have z := Shape.inside_bounds _ _ _ _ (valid 4) z
  have ng := Shape.outside_bounds _ _ _ _ (valid 3) ng
  have t : 0≤r.T := by
    have a := h.regular.evenSize
    have b := h.regular.num
    have c := h.regular.den
    change 3*(r.d+r.n)+(r.d-r.n)≤2*r.T at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro _; exact reverseOddHighFace0 h p z g
    · intro _ b1 _; exact reverseOddHighFace1 h p z g b1
    · intro _ b1 b2; exact reverseOddHighFace2 h p z g b1 b2
    · intro b0 _; exact reverseOddHighFace3 h p z g b0
    · intro b0; exact reverseOddHighFace4 h g b0
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
    · intro b0; exact reverseOddHighFace8 h p g b0
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
    · intro _; exact reverseOddHighFace9 h z g
    · intro _ b1 _; exact reverseOddHighFace5 h p z b1
    · intro _ b1 b2; exact reverseOddHighFace6 h p b1 b2
    · intro b0 b1; exact reverseOddHighFace7 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    rcases ng with g|g|g|g <;> apply positive_of_levels t
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro _ b1 _; exact reverseOddHighFace11 h p g b1
    · intro _ b1 _; exact reverseOddHighFace12 h p z g b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro b0 _ _; exact reverseOddHighFace14 h g b0
    · intro _ b1 _; exact reverseOddHighFace15 h p z b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro b0 _ _; exact reverseOddHighFace16 h p z b0
    · intro _ b1 _; exact reverseOddHighFace17 h p g b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0
    · intro b0; exact reverseOddHighFace10 h p b0
    · intro _ b1 _; exact reverseOddHighFace18 h p z g b1
    · intro _ b1 _; exact reverseOddHighFace15 h p z b1
    · intro b0 _; exact reverseOddHighFace13 h p z b0

/-- The sign holds for all denominators and both checkerboards. -/
theorem positive (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Frame false r e par sec)
    (sg : e=1 ∨ e= -1) :
    let P := fun i => (shape false r e i).contains r par sec
    (P 1 ∨ P 2) → P 4 → ¬P 3 → horizontal r e par<2*r.T*height r e par := by
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentSharedGrade
