import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.AltSevenFamily
import FLatticePaper.Tiles.LSidesOddV

/-! Placed values on expanded alternate marks. -/

namespace FLatticePaper.Tiles.WeakAltExpandedValues

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper
open Standard (IsBase oddTile)
open SurgicalWeak (regsAt regOdo)
open StandardClause (fracOdd)

open LSidesOddV (PlacedEqA)

/-- The final doubled standard odd copies and the first even copy of an
uncorrected even child. All three fields are the actual recursive parents. -/
theorem actual_even_parent_fields (f : Word → JSlice) (n : ℕ)
    (hgood : GoodBelow paperJointData f n) (v u1 u2 : Word) (hvn : v.length < n)
    (hv : ¬ IsBase v) (h2 : v.getLast? ≠ some Digit.two)
    (hreg : regsAt v = (some u1, some u2)) :
    PlacedEqA (f v).tEven (f u1).tOdd (q0Off v .p1DMinus) (q0Aff v .p1DMinus) ∧
    PlacedEqA (f v).tEven (f u1).tOdd (q0Off v .p1DMinus + vP2 v)
      (q0Aff v .p1DMinus + aP2 v) ∧
    PlacedEqA (f v).tEven (f u2).tEven (q0Off v .q1Plus) 0 := by
  have hlt₁ : u1.length < v.length := regsAt_lt v u1 (Or.inl (by rw [hreg]))
  have hlt₂ : u2.length < v.length := regsAt_lt v u2 (Or.inr (by rw [hreg]))
  have hb₁ : below f v u1 = f u1 := by simp [below, hlt₁]
  have hb₂ : below f v u2 = f u2 := by simp [below, hlt₂]
  have hs := (hgood v hvn).1
  have hR := (hs.2.2.1.2.1 hv).2.1
  let ps := tileEvenPieces paperJointData.S (fun t => (below f v t).tOdd)
    (fun t => (below f v t).tEven) (fun t => (below f v t).lOdd) v
  have haff : q0Aff v .q1Plus = 0 := (LSidesEvenK.q0Aff_zero v).2
  have hp₂ : ps[2]? =
      some (stdPiece (f u1).tOdd (q0Off v .p1DMinus) (q0Aff v .p1DMinus)) := by
    simp [ps, tileEvenPieces, hreg, regOdo, h2, hb₁]
  have hp₃ : ps[3]? =
      some (stdPiece (f u1).tOdd (q0Off v .p1DMinus + vP2 v) (q0Aff v .p1DMinus + aP2 v)) := by
    simp [ps, tileEvenPieces, hreg, regOdo, hb₁]
  have hq₄ : ps[4]? = some (stdPiece (f u2).tEven (q0Off v .q1Plus) 0) := by
    simp [ps, tileEvenPieces, hreg, regOdo, hb₂, haff]
  exact ⟨LSidesOddV.placedEqA_of_respects hR hp₂,
    LSidesOddV.placedEqA_of_respects hR hp₃,
    LSidesOddV.placedEqA_of_respects hR hq₄⟩

/-- The actual odd root field has the vertical-period law at the half
fraction. A named site witnesses the overlap of its two placements. -/
theorem initial_odd_half_period (f : Word → JSlice) (n : ℕ)
    (hgood : GoodBelow paperJointData f n) (hn : 0 < n) :
    let P := (f ([] : Word)).tOdd
    (∃ z, z ∈ P.dom ∧ z + ((-1,3) : Site) ∈ P.dom) ∧
    (∀ z, z ∈ P.dom → z + ((-1,3) : Site) ∈ P.dom →
      P.val (z + ((-1,3) : Site)) - P.val z =
        dotS (1,-2) z - h0 (-1,3)) := by
  let P := (f ([] : Word)).tOdd
  obtain ⟨β, hd, hC, -⟩ := AltSevenFamily.regOdd_data paperJointData paper_S paper_altBase f n hgood [] hn
  have hT := (hgood [] hn).2.2.1.1
  obtain ⟨α, β', hN, -, hY⟩ := hT
  obtain ⟨⟨γ, hγ⟩, -⟩ :=
    TileSlopeZeroPaper.tileSlopeZero_paper paperJointData paper_S paper_altBase f n hgood [] hn
  obtain ⟨rfl, rfl⟩ := JointRot.firstTileNormal_unique _ _ _ _ _ hN hγ
  have hfrac : fracOdd ([] : Word) = ⟨1,2⟩ := rfl
  have hx : texV2 (fracOdd ([] : Word)) = ((-1,3) : Site) := rfl
  have hY' :
      ∀ z, z ∈ P.dom → z + ((-1,3) : Site) ∈ P.dom →
        normed P 0 β' (z + ((-1,3) : Site)) =
          normed P 0 β' z + dotS (1,-2) z - h0 (-1,3) := by
    change ∀ z, z ∈ P.dom → z + texV2 (fracOdd ([] : Word)) ∈ P.dom →
      normed P 0 β' (z + texV2 (fracOdd ([] : Word))) =
        normed P 0 β' z + dotS (offsetA (fracOdd ([] : Word)).num (fracOdd ([] : Word)).den true) z -
          h0 (texV2 (fracOdd ([] : Word))) at hY
    simpa [hfrac, texV2, offsetA] using hY
  refine ⟨⟨(1,0), hC.2.1.1, ?_⟩, ?_⟩
  · have hm := hC.2.2.2.2.1.1
    rw [hx] at hm
    simpa [add_comm] using hm
  · intro z hz hs
    have e := hY' z hz hs
    simp only [normed, dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero] at e ⊢
    linarith

end FLatticePaper.Tiles.WeakAltExpandedValues
