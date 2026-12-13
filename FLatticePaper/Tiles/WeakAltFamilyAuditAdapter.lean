import FLatticePaper.Tiles.WeakAltFamilyChoice
import FLatticePaper.Tiles.TileOdometerNormalization
import FLatticePaper.Tiles.AltOriginPiece

/-! # Tile clauses under weak alternate replacement

The tile and L-corrected fields and their lower-parent lists are unchanged. -/

namespace FLatticePaper.Tiles.WeakAltFamilyAuditAdapter

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointFamilyPaper
open Standard (IsBase)

/-- A preserved slice projection has the same lower-parent function. -/
theorem below_projection (f : Word → JSlice) (o e : Word → PartialOdometer)
    (w : Word) {α : Type} (get : JSlice → α)
    (hget : ∀ u, get (withWeakAlternates f o e u) = get (f u)) :
    (fun u => get (below (withWeakAlternates f o e) w u)) =
      fun u => get (below f w u) := by
  funext u
  by_cases hu : u.length < w.length <;> simp [below, hu, hget]

/-- Both normalization identities use the unchanged tile fields at this word
and at its swapped word. -/
theorem identities_with_weak_alternates (f : Word → JSlice)
    (hf : IsJointFamily paperJointData f) (o e : Word → PartialOdometer) (w : Word) :
    TileOdometerNormalization.Identities (withWeakAlternates f o e) w := by
  have h := TileOdometerNormalization.identities_of_family
    paperJointData paper_S paper_altBase f hf w
  simpa only [TileOdometerNormalization.Identities, withWeakAlternates] using h

/-- The origin pieces are in the actual replacement family's lists, including
all lower standard, alternate and L-corrected parents. -/
theorem origin_pieces_with_weak_alternates (f : Word → JSlice)
    (hf : IsJointFamily paperJointData f) (o e : Word → PartialOdometer)
    (w : Word) (hw : ¬ IsBase w) :
    let g := withWeakAlternates f o e
    AltOriginPiece.HasOriginPiece (g w).aOdd
      (tileAltOddPieces paperJointData.S (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd)
        (fun u => (below g w u).aEven) (fun u => (below g w u).lOdd) w) ∧
    AltOriginPiece.HasOriginPiece (g w).aEven
      (tileAltEvenPieces paperJointData.S (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd)
        (fun u => (below g w u).aEven) (fun u => (below g w u).lEven) w) := by
  let g := withWeakAlternates f o e
  have stO := below_projection f o e w JSlice.tOdd (fun _ => rfl)
  have stE := below_projection f o e w JSlice.tEven (fun _ => rfl)
  have atO := below_projection f o e w JSlice.aOdd (fun _ => rfl)
  have atE := below_projection f o e w JSlice.aEven (fun _ => rfl)
  have lO := below_projection f o e w JSlice.lOdd (fun _ => rfl)
  have lE := below_projection f o e w JSlice.lEven (fun _ => rfl)
  change AltOriginPiece.HasOriginPiece (f w).aOdd
      (tileAltOddPieces paperJointData.S (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd)
        (fun u => (below g w u).aEven) (fun u => (below g w u).lOdd) w) ∧
    AltOriginPiece.HasOriginPiece (f w).aEven
      (tileAltEvenPieces paperJointData.S (fun u => (below g w u).tOdd)
        (fun u => (below g w u).tEven) (fun u => (below g w u).aOdd)
        (fun u => (below g w u).aEven) (fun u => (below g w u).lEven) w)
  rw [stO, stE, atO, atE, lO, lE]
  exact AltOriginPiece.alt_origin_pieces_of_family paperJointData paper_S paper_altBase f hf w hw

end FLatticePaper.Tiles.WeakAltFamilyAuditAdapter
