module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem compact_closure_image {S : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ × ℂ}
    (hk : IsCompact (closure S)) (hf : Continuous f) :
    f '' closure S = closure (f '' S) := by
  -- BEGIN PROOF
  refine Subset.antisymm hf.continuousOn.image_closure ?_
  exact closure_minimal (image_mono subset_closure) (hk.image hf).isClosed
  -- END PROOF

end LeanLibrary.BoundaryExtension
