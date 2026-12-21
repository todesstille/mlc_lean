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

theorem mark_radius {p : ℕ} {c x : ℂ} {A : ℂ → ℂ} (ha : FixedMark p c x A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d in 𝓝 c, ∀ y ∈ ball x ε,
      IsPeriodicPt (quadraticMap d) p y → A d = y := by
  -- BEGIN PROOF
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp ha.unique
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ball_mem_nhds c hε]
    with d hd
  intro y hy hf
  have hw : (d, y) ∈ ball (c, x) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hd, mem_ball.mp hy⟩
  exact hsub hw hf
  -- END PROOF

end LeanLibrary.AnalyticLanding
