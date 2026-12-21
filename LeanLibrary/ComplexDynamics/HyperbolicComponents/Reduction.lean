module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem attracts_minimal {p : ℕ} {c z : ℂ} (hp : 0 < p)
    (hfix : (quadraticMap c)^[p] z = z) (hv : ‖value p (c,z)‖ < 1) :
    Attracts (minimalPeriod (quadraticMap c) z) c z := by
  -- BEGIN PROOF
  let d := minimalPeriod (quadraticMap c) z
  have hpfix : IsPeriodicPt (quadraticMap c) p z := hfix
  refine ⟨hpfix.minimalPeriod_pos hp, rfl, ?_⟩
  obtain ⟨k, hk⟩ := hpfix.minimalPeriod_dvd
  have hdfix : (quadraticMap c)^[d] z = z := iterate_minimalPeriod
  have hder : HasDerivAt ((quadraticMap c)^[d]) (value d (c, z)) z :=
    ((differentiable_quadraticMap c).iterate d).differentiableAt.hasDerivAt
  have hpower : value p (c, z) = value d (c, z)^k := by
    change deriv ((quadraticMap c)^[p]) z = _
    rw [hk, Function.iterate_mul]
    exact (hder.iterate z hdfix k).deriv
  rw [hpower, Complex.norm_pow] at hv
  exact lt_of_not_ge (fun hge ↦ hv.not_ge (one_le_pow₀ hge))
  -- END PROOF

end LeanLibrary.HyperbolicComponents
