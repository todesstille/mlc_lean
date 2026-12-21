module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem transfer_shape {p : ℕ} {c z l : ℂ} {F G : ℂ → ℂ}
    (hf : Shape p c z l F) (he : F =ᶠ[𝓝 l] G) : Shape p c z l G := by
  -- BEGIN PROOF
  simpa only [Shape, he.deriv_eq, he.deriv.deriv_eq] using hf
  -- END PROOF

end LeanLibrary.BoundaryExtension
