module

public import LeanLibrary.ComplexDynamics.RepellingBarrier.Defs

public section

namespace LeanLibrary.RepellingBarrier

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
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier

theorem repelling_slope {f : ℂ → ℂ} {x : ℂ} (hd : DifferentiableAt ℂ f x)
    (hr : 1 < ‖deriv f x‖) :
    ∀ᶠ z in 𝓝[≠] x, 1 < ‖slope f x z‖ := by
  -- BEGIN PROOF
  exact hd.hasDerivAt.tendsto_slope.norm.eventually (lt_mem_nhds hr)
  -- END PROOF

end LeanLibrary.RepellingBarrier
