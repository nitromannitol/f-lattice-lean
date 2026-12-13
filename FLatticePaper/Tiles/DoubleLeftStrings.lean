import FLatticePaper.Tiles.LSidesOddH
import FLatticePaper.Tiles.BaseTwoOdd
import FLatticePaper.Tiles.SpecialCells

/-! # Left strings of the base words `2^k` (the strings behind `DoubleLeftBaseInput`)

The reversed vertical string of the odd base word `2^k` is `q^(k+1) p`; it fills the rectangle
`{0,1} × [0, 2k+3]` (`rect_qrun`). The reversed vertical string of the even base word `2^(m+1)` is
`q^(m+2) p q^(m+1) p`; it is two such runs joined by the offset `v_{p,q} = (-1,2)` (`junction_qrun`). -/

namespace FLatticePaper.Tiles.DoubleLeftStrings

open FLatticePaper.Tiles FLatticePaper.Tiles.SiteStrings

/-- The left string `q^(n+1) p` at `c` fills `[c₁, c₁+1] × [c₂, c₂ + 2n+3]`. -/
theorem rect_qrun (n : ℕ) (c x : GInt) :
    x ∈ placedSites (vRevStringAt (List.replicate (n + 1) Letter.q ++ [Letter.p]) c) ↔
      c.1 ≤ x.1 ∧ x.1 ≤ c.1 + 1 ∧ c.2 ≤ x.2 ∧ x.2 ≤ c.2 + 2 * (n : ℤ) + 3 := by
  induction n generalizing c with
  | zero =>
    have e : List.replicate (0 + 1) Letter.q ++ [Letter.p] = [Letter.q, Letter.p] := rfl
    rw [e, vRevStringAt_cons, vRevStringAt_single_p]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨c1, c2⟩ := c
    simp [placedSites, tileShape, letterZTile, vRevOffset_qp]
    omega
  | succ n ih =>
    have eL : List.replicate (n + 1 + 1) Letter.q ++ [Letter.p] =
        Letter.q :: Letter.q :: (List.replicate n Letter.q ++ [Letter.p]) := by
      simp [List.replicate_succ]
    have eX : Letter.q :: (List.replicate n Letter.q ++ [Letter.p]) =
        List.replicate (n + 1) Letter.q ++ [Letter.p] := by
      simp [List.replicate_succ]
    have hq : vRevOffset Letter.q Letter.q = ((0 : ℤ), (2 : ℤ)) := rfl
    have hl : letterZTile Letter.q = ZTile.one := rfl
    rw [eL, vRevStringAt_cons, eX, hq, hl, placedSites_cons_one, List.mem_append, ih]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨c1, c2⟩ := c
    simp [tileShape]
    omega

/-- The junction of `q^(n+1) p` and `q V`: the second run starts at the end of the first one moved by `v_{p,q}`. -/
theorem junction_qrun (n : ℕ) (c : GInt) (V : BinaryWord) :
    vRevStringAt (List.replicate (n + 1) Letter.q ++ [Letter.p] ++ Letter.q :: V) c =
      vRevStringAt (List.replicate (n + 1) Letter.q ++ [Letter.p]) c ++
        vRevStringAt (Letter.q :: V) (c + (0, 2 * (n : ℤ) + 1) + (-1, 2)) := by
  induction n generalizing c with
  | zero =>
    have eL : List.replicate (0 + 1) Letter.q ++ [Letter.p] ++ Letter.q :: V =
        Letter.q :: Letter.p :: Letter.q :: V := rfl
    have eR : List.replicate (0 + 1) Letter.q ++ [Letter.p] = [Letter.q, Letter.p] := rfl
    rw [eL, vRevStringAt_cons, vRevStringAt_cons, eR, vRevStringAt_cons, vRevStringAt_single_p]
    have hoff : c + vRevOffset Letter.q Letter.p + vRevOffset Letter.p Letter.q =
        c + (0, 2 * ((0 : ℕ) : ℤ) + 1) + (-1, 2) := by
      simp only [vRevOffset]
      ext <;> simp
    rw [hoff]
    simp [letterZTile]
  | succ n ih =>
    have eL : List.replicate (n + 1 + 1) Letter.q ++ [Letter.p] ++ Letter.q :: V =
        Letter.q :: Letter.q :: (List.replicate n Letter.q ++ [Letter.p] ++ Letter.q :: V) := by
      simp [List.replicate_succ]
    have eR : List.replicate (n + 1 + 1) Letter.q ++ [Letter.p] =
        Letter.q :: Letter.q :: (List.replicate n Letter.q ++ [Letter.p]) := by
      simp [List.replicate_succ]
    have eI : List.replicate (n + 1) Letter.q ++ [Letter.p] ++ Letter.q :: V =
        Letter.q :: (List.replicate n Letter.q ++ [Letter.p] ++ Letter.q :: V) := by
      simp [List.replicate_succ]
    have eR2 : Letter.q :: (List.replicate n Letter.q ++ [Letter.p]) =
        List.replicate (n + 1) Letter.q ++ [Letter.p] := by
      simp [List.replicate_succ]
    rw [eL, vRevStringAt_cons, ← eI, ih, eR, vRevStringAt_cons, eR2]
    have hoff : c + vRevOffset Letter.q Letter.q + (0, 2 * (n : ℤ) + 1) + (-1, 2) =
        c + (0, 2 * ((n + 1 : ℕ) : ℤ) + 1) + (-1, 2) := by
      simp only [vRevOffset]
      exact Prod.ext (by simp) (by simp; ring)
    simp only [List.cons_append]
    rw [hoff]

end FLatticePaper.Tiles.DoubleLeftStrings
