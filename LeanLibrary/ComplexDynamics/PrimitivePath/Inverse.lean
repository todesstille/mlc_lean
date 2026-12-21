module

public import LeanLibrary.ComplexDynamics.PrimitivePath.Defs

public section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

theorem coordinate_product {k j : ℂ → ℂ} {a : ℂ} (h : Coordinate k a j) :
    deriv j (k a) * deriv k a = 1 := by
  -- BEGIN PROOF
  have he : j ∘ k =ᶠ[𝓝 a] id := h.left
  rw [← deriv_comp a h.inverse.differentiableAt h.analytic.differentiableAt, he.deriv_eq, deriv_id]
  -- END PROOF

end LeanLibrary.PrimitivePath
