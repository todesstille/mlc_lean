module

public import LeanLibrary.ComplexDynamics.RayReturn.Defs

public section

namespace LeanLibrary.RayReturn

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
open LeanLibrary.RayOmission

theorem ray_steps {f : ℂ → ℂ} {γ : ℝ → ℂ} {D : ℝ}
    (hd : 0 < D) (hs : ∀ t : ℝ, 0 < t → f (γ t) = γ (D*t)) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    f^[m] (γ t) = γ (D^m * t) := by
  -- BEGIN PROOF
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', ih, hs _ (by positivity), pow_succ', mul_assoc]
  -- END PROOF

end LeanLibrary.RayReturn
