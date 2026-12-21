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

theorem barrier_of_expansion {f : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (h : ∀ z ∈ sphere x r, dist z x < dist (f z) x) : barrier f x r := by
  -- BEGIN PROOF
  intro z hz
  exact (mem_sphere.mp hz) ▸ h z hz
  -- END PROOF

end LeanLibrary.RepellingBarrier
