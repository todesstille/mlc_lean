module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem iterate_analytic {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U) (n : ℕ) :
    AnalyticOnNhd ℂ (fun c => (quadraticMap c)^[n] (g c)) U := by
  -- BEGIN PROOF
  intro c hc
  induction n with
  | zero => exact hg c hc
  | succ n ih =>
    have heq : (fun w : ℂ => (quadraticMap w)^[n + 1] (g w)) =
        (fun w => ((quadraticMap w)^[n] (g w)) ^ 2 + w) := by
      funext w
      rw [iterate_succ_apply', quadraticMap_def]
    rw [heq]
    exact (ih.fun_pow 2).fun_add analyticAt_id
  -- END PROOF

end LeanLibrary.InteriorPeriods
