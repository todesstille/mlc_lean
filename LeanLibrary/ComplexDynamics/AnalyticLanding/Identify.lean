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

theorem select_mark {p : ℕ} {c x u : ℂ} {A : ℂ → ℂ} {ε : ℝ}
    (hu : ‖u‖ = 1) (hp : 0 < p) (he : squareIter p u = u)
    (hm : ∀ᶠ d in 𝓝 c, ∀ y ∈ ball x ε, IsPeriodicPt (quadraticMap d) p y → A d = y)
    (hl : ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y, landsAt d u y → y ∈ ball x ε) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, landsAt d u (A d) := by
  -- BEGIN PROOF
  have hmem : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet := self_mem_nhdsWithin
  have hm' : ∀ᶠ d in 𝓝[mandelbrotSet] c,
      ∀ y ∈ ball x ε, IsPeriodicPt (quadraticMap d) p y → A d = y :=
    hm.filter_mono nhdsWithin_le_nhds
  filter_upwards [hmem, hl, hm'] with d hd hloc hmark
  obtain ⟨y, hy, hper⟩ := lands_periodic hd hu hp he
  rw [hmark y (hloc y hy) hper]
  exact hy
  -- END PROOF

end LeanLibrary.AnalyticLanding
