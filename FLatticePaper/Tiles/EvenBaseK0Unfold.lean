import FLatticePaper.Tiles.EvenPlusBase
import FLatticePaper.Tiles.LStepAssembly
import FLatticePaper.Tiles.SwapBaseTiles
import FLatticePaper.Tiles.ConnectedL

/-! # The even L-pieces at `2^(n+1)` (plus, base `k = 0`) over the family below, and their agreement

`LStepAssembly.evenPs D f w plus elong` is `evenLPieces` over the families `below f w`. At `w = 2^(n+1)` these families, read at
the prefix `2^n`, are the data of `f (2^n)`, and the base conditions there come from `GoodBelow D f (n+1)` alone:
`SwapBaseTiles.base_tiles_paper` gives `PaperBaseCond` for the standard odometers, and `ConnectedL.base_alt_cond` gives
`PaperAltBaseCond` for the alternate ones (no `WeakAltPart` at `w` is used). The agreement is `EvenPlusBase.plus_base_elong_agree`
and `plus_base_short_agree`. The odd analogue is `OddBaseK0Unfold.oddPs_k0_agree`. -/

namespace FLatticePaper.Tiles.EvenBaseK0Unfold

open FLatticePaper.Farey FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointGlue FLatticePaper.Tiles.Standard FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.EvenPlusBase (kappaPlus)

/-- At `w = 2^(n+1)`, the family below `w` read at the prefix `2^n` is `f (2^n)`. -/
theorem below_two (f : Word → JSlice) (n : ℕ) :
    below f (List.replicate (n + 1) Digit.two) (List.replicate n Digit.two) = f (List.replicate n Digit.two) := by
  simp [below]

/-- The base conditions at the prefix `2^n` of `2^(n+1)`, from `GoodBelow D f (n+1)` alone. -/
theorem base_two_conds (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (n : ℕ)
    (hG : GoodBelow D f (List.replicate (n + 1) Digit.two).length) :
    PaperBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).tOdd
        (f (List.replicate n Digit.two)).tEven ∧
      SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (f (List.replicate n Digit.two)).aOdd
        (f (List.replicate n Digit.two)).aEven := by
  have hu : (List.replicate n Digit.two).length < (List.replicate (n + 1) Digit.two).length := by simp
  have hb : Standard.IsBase (List.replicate n Digit.two) :=
    Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  exact ⟨SwapBaseTiles.base_tiles_paper D hS f _ hG _ hu hb,
    ConnectedL.base_alt_cond D hA f _ (hG _ hu).1 hb⟩

/-- **The plus elongated even pieces at `2^(n+1)` agree**, over the family below `2^(n+1)`, with the constants `kappaPlus n`. -/
theorem evenPs_two_plus_elong (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (n : ℕ)
    (hG : GoodBelow D f (List.replicate (n + 1) Digit.two).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (List.replicate (n + 1) Digit.two) true true) κ := by
  obtain ⟨h1, h2⟩ := base_two_conds D hS hA f n hG
  rw [← below_two f n] at h1 h2
  exact ⟨kappaPlus n, EvenPlusBase.plus_base_elong_agree D.S hS
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).tOdd)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).tEven)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).aOdd)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).aEven) n h1 h2⟩

/-- **The plus short even pieces at `2^(n+1)` agree** (`elong = false`), over the family below `2^(n+1)`, with the constants
`kappaPlus n`. -/
theorem evenPs_two_plus_short (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice) (n : ℕ)
    (hG : GoodBelow D f (List.replicate (n + 1) Digit.two).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (List.replicate (n + 1) Digit.two) true false) κ := by
  obtain ⟨h1, h2⟩ := base_two_conds D hS hA f n hG
  rw [← below_two f n] at h1 h2
  exact ⟨kappaPlus n, EvenPlusBase.plus_base_short_agree D.S hS
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).tOdd)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).tEven)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).aOdd)
    (fun u => (below f (List.replicate (n + 1) Digit.two) u).aEven) n h1 h2⟩

end FLatticePaper.Tiles.EvenBaseK0Unfold
