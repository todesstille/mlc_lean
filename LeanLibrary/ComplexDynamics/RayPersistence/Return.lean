module

public import LeanLibrary.ComplexDynamics.RayPersistence.Defs

public section

namespace LeanLibrary.RayPersistence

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
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn

theorem periodic_end {c u x : ℂ} {p : ℕ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (he : squareIter p u = u) (hl : landsAt c u x) :
    IsPeriodicPt (quadraticMap c) p x := by
  -- BEGIN PROOF
  exact endpoint_fixed (chosen_chart hc).toExternalSeries hu he hl
  -- END PROOF

end LeanLibrary.RayPersistence
