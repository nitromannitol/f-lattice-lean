import FLatticePaper.FlatPlusHeadline
import FLatticePaper.FlatMinusHeadline
import FLatticePaper.StepHeadline
import FLatticePaper.TraceHeadline
import FLatticePaper.MainTheorems
import FLatticePaper.Plane.GlobalOdometersAll
import FLatticePaper.OdometersInputs
import FLatticePaper.Section9.OdometersFinal
import FLatticePaper.Theorems

/-! The axiom report of the headline declarations. CI compiles this file with `lake env lean` and requires the three standard
axioms `propext`, `Classical.choice` and `Quot.sound` (and no `sorryAx`) for each report. -/

#print axioms FLatticePaper.odometersTheorem_no_flatP
#print axioms FLatticePaper.odometersTheorem_no_flat
#print axioms FLatticePaper.StepHeadline.odometersTheorem_of_steps
#print axioms FLatticePaper.odometersTheorem_no_hbd
#print axioms FLatticePaper.hyperbola_of_odometersTheorem
#print axioms FLatticePaper.circlePacking_of_odometersTheorem
#print axioms FLatticePaper.GlobalOdometers.global_odometers_all
#print axioms FLatticePaper.OdometersInputs.odometersTheorem_of_inputs
#print axioms FLatticePaper.Section9.odometersTheorem
#print axioms FLatticePaper.Section9.wordTarget_all
#print axioms FLatticePaper.circlePackingTheorem
#print axioms FLatticePaper.hyperbolaTheorem
