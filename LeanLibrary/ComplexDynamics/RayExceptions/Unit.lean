module

public import LeanLibrary.ComplexDynamics.RayExceptions.Defs

public section

namespace LeanLibrary.RayExceptions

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
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary

theorem unit_of_neutral {p : ℕ} {c u x : ℂ} (hc : c ∈ mandelbrotSet) (hp : 0 < p)
    (hu : periodicDirection p u) (hl : landsAt c u x)
    (hn : ¬ 1 < ‖deriv ((quadraticMap c)^[p]) x‖) : UnitTime c x p := by
  -- BEGIN PROOF
  exact ⟨hp, periodic_end hc hu.1 hu.2 hl,
    (snail_for_ray (chosen_chart hc) hu.1 hp hu.2 hl).resolve_left hn⟩
  -- END PROOF

end LeanLibrary.RayExceptions
