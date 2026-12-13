import FLatticePaper.Tiles.LPairBase
import FLatticePaper.Tiles.CorrectedLQOppStd

/-! # Determinant bounds for the positive opposite overlap

For a pure-two prefix, the standard odd tile and its alternate head have explicit
bounds in the two directions used to separate the copies of the even child. -/

namespace FLatticePaper.Tiles.LOppPureTwoBounds

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard LCorrecProps JointFamily

/-- The odd tile at a pure-two word has nonnegative height and transverse determinant. -/
theorem odd_height_cross_nonneg (m : ℕ) (z : Site) (hz : z ∈ oddTile (LBaseHeads.twos m)) :
    0 ≤ z.2 ∧ z.2 ≤ 2 * (2 * (m : ℤ) + 3) - 2 ∧
      0 ≤ CorrectedCellsBands.cross z ((-1 : ℤ), 2 * (m : ℤ) + 3) := by
  obtain ⟨a, b⟩ := z
  rw [SiteBase.oddTile_rep_two, BaseTileProps.mem_nstairN_ab,
    BaseTileProps.mem_nstairF_ab _ (by omega)] at hz
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hmul : 0 ≤ (2 * (m : ℤ) + 3) * a :=
    mul_nonneg (by omega) ha
  simp only [CorrectedCellsBands.cross]
  constructor
  · exact hb
  constructor
  · omega
  · nlinarith only [hmul, hb]

/-- The longitudinal determinant bounds of the pure-two standard odd tile. -/
theorem odd_longitudinal_bounds (m : ℕ) (z : Site) (hz : z ∈ oddTile (LBaseHeads.twos m)) :
    -2 * (2 * (m : ℤ) + 2) ≤
        CorrectedCellsBands.cross ((2 * (m : ℤ) + 4, 2 * (m : ℤ) + 2) : Site) z ∧
      CorrectedCellsBands.cross ((2 * (m : ℤ) + 4, 2 * (m : ℤ) + 2) : Site) z ≤
        (2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 3 := by
  have h := LPairBase.lam_odd_twos m z hz
  constructor <;> nlinarith [h.1, h.2]

/-- The two upper determinant bounds for the alternate head of a pure-two word. -/
theorem head_determinant_bounds (m : ℕ) (z : Site) (hz : z ∈ altOddT (LBaseHeads.twos m)) :
    CorrectedCellsBands.cross z ((-1 : ℤ), 2 * (m : ℤ) + 3) ≤
        (2 * (m : ℤ) + 3) ^ 2 + 3 * (2 * (m : ℤ) + 3) - 4 ∧
      CorrectedCellsBands.cross ((2 * (m : ℤ) + 4, 2 * (m : ℤ) + 2) : Site) z ≤
        2 * ((2 * (m : ℤ) + 3) ^ 2 + 2 * (2 * (m : ℤ) + 3) - 1) -
          2 * (2 * (m : ℤ) + 2) - 2 := by
  have hs := (LDisjointBase.head_s_twos m z hz).2
  rw [LDisjointBase.bO_twos] at hs
  have hl := (LPairBase.lam_alt_twos m z hz).2
  constructor
  · nlinarith [hs]
  · nlinarith [hl]

/-- The stem bounds separate it from the translated even tile, the two right odd
copies, and the exterior odd copy. -/
theorem stem_separation (d f r height longitudinal : ℤ)
    (hd : 3 ≤ d) (hf : d ≤ f) (hr : 1 ≤ r)
    (hh : height ≤ r * (d - 1)) (hl : longitudinal ≤ 0) :
    longitudinal < 2 * f - 2 * (d - 1) ∧
      height < 1 + r * (d - 1) ∧
      longitudinal < 2 * (d + 1) + (2 * r + 1) * f - 2 * (d - 1) := by
  have hrf : 0 ≤ (2 * r + 1) * f := mul_nonneg (by omega) (by omega)
  constructor
  · omega
  constructor <;> omega

/-- The head bounds separate it from the translated even tile, the two right odd
copies, and the exterior odd copy. -/
theorem head_separation (d f r transverse longitudinal : ℤ)
    (hf : d ≤ f)
    (ht : transverse ≤ d - 1)
    (hl : longitudinal ≤ 2 * (d + 1) + (2 * r + 1) * f - 2 * (d - 1) - 2) :
    transverse < f ∧ transverse < d + 1 ∧
      longitudinal < 2 * (d + 1) + (2 * r + 1) * f - 2 * (d - 1) := by
  constructor
  · omega
  constructor <;> omega

/-- The six-piece exclusion in scalar form. The two unconstrained alternatives
are the even register copy and the odd copy at the second even period. -/
theorem six_piece_separation (d f r height transverse longitudinal : ℤ) (Q P : Prop)
    (hd : 3 ≤ d) (hf : d ≤ f) (hr : 1 ≤ r) (hh : 0 ≤ height)
    (hpieces : Q ∨
      (f ≤ transverse ∧ 2 * f - 2 * (d - 1) ≤ longitudinal) ∨
      (1 + r * (d - 1) ≤ height ∧ d + 1 ≤ transverse) ∨
      (1 + r * (d - 1) ≤ height ∧ d + 1 ≤ transverse) ∨ P ∨
      2 * (d + 1) + (2 * r + 1) * f - 2 * (d - 1) ≤ longitudinal)
    (hcorrection : height < 0 ∨
      (height ≤ r * (d - 1) ∧ longitudinal ≤ 0) ∨
      (transverse ≤ d - 1 ∧
        longitudinal ≤ 2 * (d + 1) + (2 * r + 1) * f - 2 * (d - 1) - 2)) :
    Q ∨ P := by
  rcases hcorrection with hbridge | hstem | hhead
  · omega
  · have hs := stem_separation d f r height longitudinal hd hf hr hstem.1 hstem.2
    rcases hpieces with hq | hq | hp | hp | hp | hp
    · exact Or.inl hq
    · omega
    · omega
    · omega
    · exact Or.inr hp
    · omega
  · have hs := head_separation d f r transverse longitudinal hf hhead.1 hhead.2
    rcases hpieces with hq | hq | hp | hp | hp | hp
    · exact Or.inl hq
    · omega
    · omega
    · omega
    · exact Or.inr hp
    · omega

/-- The required placed-set inclusion for the positive correction at a pure-two prefix. -/
def PositiveOppositeOverlap : Prop :=
  ∀ (m k : ℕ),
    let u := LBaseHeads.twos (m + 1) ++ List.replicate (k + 1) Digit.three
    ∀ y ∈ evenLCells u true false,
      y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈ evenTile u →
        y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈ evenTile u.dropLast ∨
          y - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈
            shift (oddTile (LBaseHeads.twos m)) (vQ2 u)

end FLatticePaper.Tiles.LOppPureTwoBounds
