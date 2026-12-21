module

public import LeanLibrary.ComplexDynamics.AnalyticLanding.Defs

public section

namespace LeanLibrary.AnalyticLanding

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

theorem mark_shared {p : ℕ} {c x u v : ℂ} {A : ℂ → ℂ} (ha : RayMark p c u x A)
    (hv : ∀ᶠ d in 𝓝[mandelbrotSet] c, landsAt d v (A d)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∃ y, landsAt d u y ∧ landsAt d v y := by
  -- BEGIN PROOF
  filter_upwards [ha.landing, hv] with d hu hv'
  exact ⟨A d, hu, hv'⟩
  -- END PROOF

end LeanLibrary.AnalyticLanding
