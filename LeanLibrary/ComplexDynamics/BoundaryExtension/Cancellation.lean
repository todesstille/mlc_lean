module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem short_return {d k : ℕ} {c z : ℂ} {A : ℂ × ℂ → ℂ} (hk : 0 < k)
    (ha : Continuous A) (hv : A (c,z) = k)
    (he : ∀ a x, (quadraticMap a)^[d*k] x - x = ((quadraticMap a)^[d] x - x) * A (a,x)) :
    ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), (quadraticMap w.1)^[d*k] w.2 = w.2 →
      (quadraticMap w.1)^[d] w.2 = w.2 := by
  -- BEGIN PROOF
  have hne : A (c,z) ≠ 0 := by
    rw [hv]
    exact Nat.cast_ne_zero.mpr hk.ne'
  filter_upwards [ha.continuousAt.eventually_ne hne] with w hw
  intro hfixed
  have heq : ((quadraticMap w.1)^[d] w.2 - w.2) * A w = 0 :=
    (he w.1 w.2).symm.trans (sub_eq_zero.mpr hfixed)
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hw)
  -- END PROOF

end LeanLibrary.BoundaryExtension
