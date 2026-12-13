import FLatticePaper.Tiles.JointFamily

/-! # Additivity of the alternate offsets and affine factors in the coefficient

The offsets `altOff w c` and the affine factors `altAff w c` are linear in the coefficient vector `c : AltCoeff`. Hence the
odd L-correction pieces of `3^P 2^(k+1)` are those of `3^P 2^k` translated by `altOff pre e4` (the shift `t` of the stems and
heads), since the coefficient of the `k`-th stem is `k • e4`. -/

namespace FLatticePaper.Tiles.OddAltLinear

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.SurgicalAlt

theorem altOff_add (w : Word) (c d : AltCoeff) : altOff w (c + d) = altOff w c + altOff w d := by
  unfold altOff coeffOff
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.snd_add]
    ring
  · simp only [Prod.fst_add, Prod.snd_add]
    ring

theorem altAff_add (w : Word) (c d : AltCoeff) : altAff w (c + d) = altAff w c + altAff w d := by
  unfold altAff coeffAffine
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.snd_add]
    ring
  · simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- The offset of the coefficient `(j+1) • c` is the offset of `j • c` plus the offset of `c`. -/
theorem altOff_succ_smul (w : Word) (j : ℤ) (c : AltCoeff) :
    altOff w ((j + 1) • c) = altOff w (j • c) + altOff w c := by
  rw [add_smul, one_smul, altOff_add]

/-- The affine factor of `(j+1) • c` is the affine factor of `j • c` plus that of `c`. -/
theorem altAff_succ_smul (w : Word) (j : ℤ) (c : AltCoeff) :
    altAff w ((j + 1) • c) = altAff w (j • c) + altAff w c := by
  rw [add_smul, one_smul, altAff_add]

end FLatticePaper.Tiles.OddAltLinear
