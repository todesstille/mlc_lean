module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Defs

public section

namespace LeanLibrary.CanonicalRays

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability

theorem canonical_external {c z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hg : ExteriorChart c (seriesAt c)) (hz : z ∈ puncturedBall) :
    externalAt (c,z) = externalPoint g z := by
  -- BEGIN PROOF
  exact congrArg (fun w : ℂ => w / z) (unique_series hg.toExternalSeries h hz.1)
  -- END PROOF

end LeanLibrary.CanonicalRays
