module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Defs

public section

namespace LeanLibrary.UniformRayBand

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar

theorem radii_approach {u : ℕ → ℂ} {t : ℕ → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (ht : ∀ i, 0 < t i) (hl : Tendsto t atTop (𝓝 0)) :
    Approach (fun i => radiusPoint (u i) (t i)) := by
  -- BEGIN PROOF
  have ha (i : ℕ) := ray_arg (hu i) (ht i)
  exact ⟨fun i => (ha i).1, hl.congr' (Eventually.of_forall fun i => (ha i).2.symm)⟩
  -- END PROOF

end LeanLibrary.UniformRayBand
