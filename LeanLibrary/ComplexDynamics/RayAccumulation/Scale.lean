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

theorem scale_depths {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) (hl : Tendsto t atTop (𝓝 0)) (m : ℕ) :
    (∀ k, 0 < (2 : ℝ)^m * t k) ∧ Tendsto (fun k => (2 : ℝ)^m * t k) atTop (𝓝 0) := by
  -- BEGIN PROOF
  refine ⟨fun k ↦ mul_pos (by positivity) (ht k), ?_⟩
  simpa only [mul_zero] using hl.const_mul ((2 : ℝ) ^ m)
  -- END PROOF

end LeanLibrary.RayAccumulation
