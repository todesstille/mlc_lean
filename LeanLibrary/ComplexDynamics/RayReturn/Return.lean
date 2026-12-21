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

theorem return_bound {g f : ℂ → ℂ} {c u : ℂ} {D : ℝ} {m : ℕ}
    (h : ExteriorChart c g) (hu : ‖u‖ = 1) (hd : 2 ≤ D) (hm : 2 ≤ m)
    (hs : ∀ t : ℝ, 0 < t → f (dynRay g u t) = dynRay g u (D*t))
    (hl : ∀ t : ℝ, 0 < t → f^[m] (dynRay g u t) = dynRay g u (D^m*t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (dynRay g u t) - dynRay g u t‖ ≤
      probeCost D * ‖f^[m] (dynRay g u t) - dynRay g u t‖ := by
  -- BEGIN PROOF
  filter_upwards [small_depth hd] with t ht
  rw [hs t ht.1, hl t ht.1]
  exact ray_omission h hu hd ht.1 ht.2 hm
  -- END PROOF

end LeanLibrary.RayReturn
