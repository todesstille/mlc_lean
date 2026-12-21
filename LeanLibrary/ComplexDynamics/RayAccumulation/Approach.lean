module

public import LeanLibrary.ComplexDynamics.RayAccumulation.Defs

public section

namespace LeanLibrary.RayAccumulation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays

theorem ray_approach {u : ℂ} {t : ℕ → ℝ} (hu : ‖u‖ = 1) (ht : ∀ k, 0 < t k)
    (hl : Tendsto t atTop (𝓝 0)) :
    Approach (fun k => radiusPoint u (t k)) := by
  -- BEGIN PROOF
  exact ⟨fun n => (ray_arg hu (ht n)).1,
    hl.congr' (Eventually.of_forall fun n => (ray_arg hu (ht n)).2.symm)⟩
  -- END PROOF

end LeanLibrary.RayAccumulation
