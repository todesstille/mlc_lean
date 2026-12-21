module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Defs

public section

namespace LeanLibrary.BottcherUniqueness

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

theorem agree_rays {f g : ℂ → ℂ} {u : ℂ} (he : EqOn f g unitBall) (hu : ‖u‖ = 1) :
    EqOn (dynRay f u) (dynRay g u) (Ioi 0) := by
  -- BEGIN PROOF
  intro t ht
  change 0 < t at ht
  simp only [dynRay, externalPoint, he (ray_arg hu ht).1.1]
  -- END PROOF

end LeanLibrary.BottcherUniqueness
