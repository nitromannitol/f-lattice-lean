import FLatticePaper.Tiles.CorrectedWordCoverage
import FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowEven
import FLatticePaper.Tiles.CorrectedRegisterLongOneDirectLowEven
import FLatticePaper.Tiles.CorrectedRegisterShortOneDirectLowOdd
import FLatticePaper.Tiles.CorrectedRegisterLongOneDirectLowOdd

/-! Both corrected diagrams at actual words of the first sector and positive old determinant. -/

namespace FLatticePaper.Tiles.CorrectedWordOneLow

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard
open CorrectedRegisterWords CorrectedDomainLattice CorrectedRegisterDiagram CorrectedRegisterFaces
open CorrectedWordCoverage

/-- At every non-base preceding word starting with three and having positive old
determinant, both corrected register diagrams cover exactly their target on the
whole physical lattice, for every positive length after a one. -/
theorem coverage (xs : Word) (hw : ¬ IsBase (.three::xs)) (long : Bool) (N : ℕ) (hN : 0 < N) (z : Site)
    (sign : (parentsAt (.three::xs)).odd.det (parentsAt (.three::xs)).even=1) :
    let P := parentsAt (.three::xs)
    let par := CorrectedCellsBands.oddSite z
    let r := register P true N (chart (P.current .odd) (representative z))
    let shape := CorrectedRegisterDiagram.corrected r true (-1) long
    Covers (fun i => exact ((shape i).probe r par 0)) long 8 := by
  intro P par r shape
  have prev : -(parentsAt (.three::xs)).odd.det (parentsAt (.three::xs)).even= -1 := by omega
  have goal := CorrectedWordCoverage.corrected .three xs hw true long N hN z
  dsimp only at goal
  rw [prev] at goal
  apply goal
  change Regular r true 0 → r.M ∣ r.S →
    (∀ i : ℕ, (shape i).lattice r 1 par 0) → Covers (fun i => (shape i).contains r par 0) long 8
  intro hr dim lat
  dsimp only [shape] at lat ⊢
  cases long <;> cases hp : par <;> rw [hp] at lat
  · exact CorrectedRegisterShortOneDirectLowEven.coverage r hr dim fun i => lat i.val
  · exact CorrectedRegisterShortOneDirectLowOdd.coverage r hr dim fun i => lat i.val
  · exact CorrectedRegisterLongOneDirectLowEven.coverage r hr dim fun i => lat i.val
  · exact CorrectedRegisterLongOneDirectLowOdd.coverage r hr dim fun i => lat i.val

end FLatticePaper.Tiles.CorrectedWordOneLow
