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

theorem iterate_limit {c u x : ℂ} {g : ℂ → ℂ} {t : ℕ → ℝ} (h : ExternalSeries c g)
    (hu : ‖u‖ = 1) (ht : ∀ k, 0 < t k) (hx : Tendsto (dynRay g u ∘ t) atTop (𝓝 x)) (m : ℕ) :
    Tendsto (fun k => dynRay g (squareIter m u) (2^m * t k)) atTop (𝓝 ((quadraticMap c)^[m] x)) := by
  -- BEGIN PROOF
  have hc := ((differentiable_quadraticMap c).continuous.iterate m).continuousAt (x := x)
  exact (hc.tendsto.comp hx).congr' (Eventually.of_forall fun k => ray_iterate h hu (ht k) m)
  -- END PROOF

end LeanLibrary.RayAccumulation
