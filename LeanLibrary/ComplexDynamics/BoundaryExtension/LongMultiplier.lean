module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem long_regular {d q : ℕ} {c z : ℂ} {x μ : ℂ → ℂ}
    (hd : 0 < d) (hq : 1 < q) (he : minimalPeriod (quadraticMap c) z = d)
    (hr : IsPrimitiveRoot (value d (c,z)) q) (hx : Satellite.Parent (family c d) z x)
    (hm : HasDerivAt μ (-(q : ℂ) * deriv (Satellite.old (family c d) x q) 0) 0) :
    deriv μ 0 ≠ 0 := by
  -- BEGIN PROOF
  have hqp : 0 < q := Nat.zero_lt_of_lt hq
  have hr' : IsPrimitiveRoot (deriv ((quadraticMap c)^[d]) z) q := hr
  have hn := hr'.ne_zero hqp.ne'
  have hreg := multiplier_deriv_ne_zero hd he hn (hr'.ne_one hq)
    (hr'.norm'_eq_one hqp.ne').le hx
  have hfun : multiplier c d x = Satellite.old (family c d) x 1 := by
    funext t
    simp only [multiplier, Satellite.old, pow_one]
  have han : AnalyticAt ℂ (multiplier c d x) 0 := by
    rw [hfun]
    exact Satellite.analytic_old (analytic_family c d (0, z)) hx 1
  have hbase : multiplier c d x 0 ≠ 0 := by
    simpa only [multiplier, family, add_zero, hx.value] using hn
  exact new_multiplier_regular hqp han hbase hreg hm
  -- END PROOF

end LeanLibrary.BoundaryExtension
