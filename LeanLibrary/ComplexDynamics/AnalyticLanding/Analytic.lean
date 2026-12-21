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

theorem mark_multiplier {p : ℕ} {c x : ℂ} {A : ℂ → ℂ} (ha : FixedMark p c x A) :
    AnalyticAt ℂ (fun d => deriv ((quadraticMap d)^[p]) (A d)) c := by
  -- BEGIN PROOF
  have h (n : ℕ) :
      AnalyticAt ℂ (fun d => (quadraticMap d)^[n] (A d)) c ∧
        AnalyticAt ℂ (fun d => deriv ((quadraticMap d)^[n]) (A d)) c := by
    induction n with
    | zero =>
        simpa only [Function.iterate_zero, id_eq, deriv_id] using
          And.intro ha.analytic (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) c)
    | succ n ih =>
        constructor
        · simp only [Function.iterate_succ_apply', quadraticMap_def]
          exact (ih.1.fun_pow 2).fun_add analyticAt_id
        · have he (d : ℂ) : deriv ((quadraticMap d)^[n.succ]) (A d) =
              (2 * (quadraticMap d)^[n] (A d)) * deriv ((quadraticMap d)^[n]) (A d) := by
            rw [Function.iterate_succ', deriv_comp, deriv_quadraticMap]
            · exact differentiableAt_quadraticMap _ _
            · exact ((differentiable_quadraticMap d).iterate n).differentiableAt
          simp only [he]
          exact (analyticAt_const.fun_mul ih.1).fun_mul ih.2
  exact (h p).2
  -- END PROOF

end LeanLibrary.AnalyticLanding
