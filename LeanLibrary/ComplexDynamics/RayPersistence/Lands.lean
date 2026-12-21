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

theorem lands_periodic {c u : ℂ} {p : ℕ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) :
    ∃ x, landsAt c u x ∧ IsPeriodicPt (quadraticMap c) p x := by
  -- BEGIN PROOF
  obtain ⟨x, _, hl, hper, _, _⟩ := periodic_landing (chosen_chart hc) hu hp he
  exact ⟨x, hl, hper⟩
  -- END PROOF

end LeanLibrary.RayPersistence
