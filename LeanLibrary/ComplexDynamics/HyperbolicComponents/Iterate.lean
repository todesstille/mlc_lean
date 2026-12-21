module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem period_power {p d : ℕ} {c z : ℂ} (hd0 : 0 < d) (hd : d ∣ p)
    (hf : (quadraticMap c)^[d] z = z) :
    (quadraticMap c)^[p] z = z ∧ value p (c,z) = value d (c,z) ^ (p / d) := by
  -- BEGIN PROOF
  have hperiod : IsPeriodicPt (quadraticMap c) d z := hf
  refine ⟨hperiod.trans_dvd hd, ?_⟩
  obtain ⟨k, rfl⟩ := hd
  have hdiff := (differentiable_quadraticMap c).iterate d z
  have hiter := HasDerivAt.iterate z hdiff.hasDerivAt hf k
  change deriv ((quadraticMap c)^[d * k]) z = deriv ((quadraticMap c)^[d]) z ^ (d * k / d)
  rw [Function.iterate_mul, Nat.mul_div_cancel_left _ hd0]
  exact hiter.deriv
  -- END PROOF

end LeanLibrary.HyperbolicComponents
