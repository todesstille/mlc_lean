module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem pair_fiber_singleton {K : ℕ → Set ℂ} {x : ℂ}
    (hs : ∀ i, ∀ y ∈ mandelbrotSet, y ∉ K i → RaySeparates x y)
    (hk : (⋂ i, K i) ⊆ {x}) : rayPairFiber x ⊆ {x} := by
  -- BEGIN PROOF
  rintro y ⟨hyM, hy⟩
  apply hk
  apply Set.mem_iInter.mpr
  intro i
  exact Classical.byContradiction (fun h => hy (hs i y hyM h))
  -- END PROOF

end LeanLibrary.ParameterRayCuts
