module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem power_derivative {p k : ℕ} {c l : ℂ} {x : ℂ → ℂ} (hk : 1 < k)
    (hr : IsPrimitiveRoot l k) (hm : AnalyticAt ℂ (multiplier c p x) 0)
    (h0 : multiplier c p x 0 = l) :
    deriv (Satellite.old (family c p) x k) 0 * l = (k : ℂ) * deriv (multiplier c p x) 0 := by
  -- BEGIN PROOF
  have hpow : l ^ (k - 1) * l = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hk.le, hr.pow_eq_one]
  change deriv (fun t ↦ multiplier c p x t ^ k) 0 * l = _
  rw [(hm.differentiableAt.hasDerivAt.fun_pow k).deriv, h0]
  calc
    _ = (k : ℂ) * deriv (multiplier c p x) 0 * (l ^ (k - 1) * l) := by ring
    _ = _ := by rw [hpow, mul_one]
  -- END PROOF

end LeanLibrary.SatelliteTangency
