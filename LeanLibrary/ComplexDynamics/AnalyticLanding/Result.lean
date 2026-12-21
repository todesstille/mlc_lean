module

public import LeanLibrary.ComplexDynamics.AnalyticLanding.Branch
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Separation
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Tube
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Identify
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Analytic
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Repelling
public import LeanLibrary.ComplexDynamics.AnalyticLanding.Shared

public section
noncomputable section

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

variable {p : ℕ} {c x u v : ℂ} {A : ℂ → ℂ}

theorem follows_mark (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hp : 0 < p)
    (he : squareIter p u = u) (hl : landsAt c u x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) (ha : FixedMark p c x A) :
    RayMark p c u x A := by
  obtain ⟨r,h0,hm⟩ := mark_radius ha
  exact ⟨ha,select_mark hu hp he hm (stable_landing hc hu hp he hl hr h0)⟩

theorem landing_branch (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hp : 0 < p)
    (he : squareIter p u = u) (hl : landsAt c u x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) :
    ∃ A, RayMark p c u x A ∧ ∀ᶠ d in 𝓝 c, 1 < ‖deriv ((quadraticMap d)^[p]) (A d)‖ := by
  obtain ⟨B,hB⟩ := fixed_mark (periodic_end hc hu he hl) (repelling_ne_one hr)
  exact ⟨B,follows_mark hc hu hp he hl hr hB,mark_repels hB hr (mark_multiplier hB)⟩

theorem persist_pair (hc : c ∈ mandelbrotSet) (hp : 0 < p)
    (hu : ‖u‖ = 1) (heu : squareIter p u = u) (hlu : landsAt c u x)
    (hv : ‖v‖ = 1) (hev : squareIter p v = v) (hlv : landsAt c v x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∃ y, landsAt d u y ∧ landsAt d v y := by
  obtain ⟨B,hB,_⟩ := landing_branch hc hu hp heu hlu hr
  exact mark_shared hB (follows_mark hc hv hp hev hlv hr hB.toFixedMark).landing

end LeanLibrary.AnalyticLanding
