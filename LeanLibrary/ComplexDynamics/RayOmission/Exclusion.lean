module

public import LeanLibrary.ComplexDynamics.RayOmission.Defs

public section

namespace LeanLibrary.RayOmission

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
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk

theorem window_omits {g : ℂ → ℂ} {c u : ℂ} {D t : ℝ} {m : ℕ} (h : ExteriorChart c g)
    (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t) (hm : 2 ≤ m)
    (hr : ∀ w ∈ unitBall, probeArg u D t w ∈ puncturedBall ∧ depth (probeArg u D t w) < t*(2*D)) :
    dynRay g u (D^m*t) ∉ rayWindow g u D t '' unitBall := by
  -- BEGIN PROOF
  have hp : 0 < D := by linarith
  obtain ⟨hz, hdepth⟩ := ray_arg hu (mul_pos (pow_pos hp m) ht)
  rintro ⟨w, hw, he⟩
  obtain ⟨hw', hb⟩ := hr w hw
  change externalPoint g (probeArg u D t w) = externalPoint g (radiusPoint u (D ^ m * t)) at he
  rw [h.bijective.injOn hw' hz he, hdepth] at hb
  have hle := mul_le_mul_of_nonneg_right (power_large hd hm) ht.le
  nlinarith
  -- END PROOF

end LeanLibrary.RayOmission
