module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem cut_excludes {B : Set ℂ} {x y : ℂ}
    (hi : frontier (connectedComponentIn Bᶜ x) ⊆ B)
    (hy : y ∉ B) (hn : y ∉ connectedComponentIn Bᶜ x) :
    y ∉ closure (connectedComponentIn Bᶜ x) := by
  -- BEGIN PROOF
  intro hc
  exact hy (hi ⟨hc, fun h => hn (interior_subset h)⟩)
  -- END PROOF

end LeanLibrary.ParameterRayCuts
