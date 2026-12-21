module

public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

def RaySeparates (x y : ℂ) : Prop :=
  ∃ u v r : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ ParameterLands u r ∧ ParameterLands v r ∧
    x ≠ r ∧ y ≠ r ∧ y ∉ connectedComponentIn (closedTrace u r ∪ closedTrace v r)ᶜ x

def rayPairFiber (x : ℂ) := {y ∈ mandelbrotSet | ¬ RaySeparates x y}

end LeanLibrary.ParameterRayCuts
