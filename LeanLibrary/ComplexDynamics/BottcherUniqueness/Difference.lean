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

theorem series_difference {f g : ℂ → ℂ} {c z : ℂ} (hf : ExternalSeries c f) (hg : ExternalSeries c g)
    (hz : z ∈ unitBall) :
    (f z - g z) * (f z + g z) = f (z^2) - g (z^2) := by
  -- BEGIN PROOF
  calc
    (f z - g z) * (f z + g z) = f z ^ 2 - g z ^ 2 := by ring
    _ = f (z ^ 2) - g (z ^ 2) := by
      rw [hf.equation z hz, hg.equation z hz]
      ring
  -- END PROOF

end LeanLibrary.BottcherUniqueness
