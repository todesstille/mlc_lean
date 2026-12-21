module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem double_pole {p : ℕ} {z : ℕ → ℂ} (u : ℕ → ℂ)
    (hp : 0 < p) (hfirst : ∀ i < p, z i = z 0 → i = 0) :
    Tendsto (fun w => (w - z 0)^2 * form p z u w) (𝓝[≠] (z 0)) (𝓝 1) := by
  -- BEGIN PROOF
  have hsub (a : ℂ) : ContinuousAt (fun w : ℂ ↦ w - a) (z 0) :=
    continuousAt_id.sub continuousAt_const
  have hterm (i : ℕ) (hi : i ∈ Finset.range p) :
      Tendsto (fun w ↦ (w - z 0)^2 * polar (z i) (u i) w) (𝓝[≠] (z 0))
        (𝓝 (if i = 0 then (1 : ℂ) else 0)) := by
    by_cases h : i = 0
    · subst i
      rw [ite_eq_left rfl]
      have hcont : ContinuousAt (fun w ↦ 1 + u 0 * (w - z 0)) (z 0) :=
        continuousAt_const.add (continuousAt_const.mul (hsub (z 0)))
      have ht : Tendsto (fun w ↦ 1 + u 0 * (w - z 0)) (𝓝[≠] (z 0)) (𝓝 1) := by
        simpa only [sub_self, mul_zero, add_zero] using hcont.continuousWithinAt.tendsto
      have hne : ∀ᶠ w in 𝓝[≠] (z 0), w ≠ z 0 := self_mem_nhdsWithin
      refine ht.congr' (hne.mono (fun w hw ↦ ?_))
      have hw' : w - z 0 ≠ 0 := sub_ne_zero.mpr hw
      change 1 + u 0 * (w - z 0) = (w - z 0)^2 * polar (z 0) (u 0) w
      rw [polar]
      field_simp [hw']
    · have hne : z 0 - z i ≠ 0 := sub_ne_zero.mpr (fun he ↦ h (hfirst i (Finset.mem_range.mp hi) he.symm))
      have hpolar : ContinuousAt (polar (z i) (u i)) (z 0) :=
        (continuousAt_const.div ((hsub (z i)).pow 2) (pow_ne_zero _ hne)).add
          (continuousAt_const.div (hsub (z i)) hne)
      have hcont : ContinuousAt (fun w ↦ (w - z 0)^2 * polar (z i) (u i) w) (z 0) :=
        ((hsub (z 0)).pow 2).mul hpolar
      simpa only [ite_eq_right h, sub_self, zero_pow two_ne_zero, zero_mul] using
        hcont.continuousWithinAt.tendsto
  simpa only [form, Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_range.mpr hp, ite_eq_left] using
    tendsto_finsetSum (Finset.range p) hterm
  -- END PROOF

end LeanLibrary.MultiplierRegularity
