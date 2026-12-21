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

theorem mark_repels {p : ℕ} {c x : ℂ} {A : ℂ → ℂ} (ha : FixedMark p c x A)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖)
    (hm : AnalyticAt ℂ (fun d => deriv ((quadraticMap d)^[p]) (A d)) c) :
    ∀ᶠ d in 𝓝 c, 1 < ‖deriv ((quadraticMap d)^[p]) (A d)‖ := by
  -- BEGIN PROOF
  have h : 1 < ‖deriv ((quadraticMap c)^[p]) (A c)‖ := by
    rwa [ha.center]
  exact hm.continuousAt.norm (lt_mem_nhds h)
  -- END PROOF

end LeanLibrary.AnalyticLanding
