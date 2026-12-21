module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem simple_residue {p : ℕ} {z u : ℕ → ℂ}
    (hp : 0 < p) (hfirst : ∀ i < p, z i = z 0 → i = 0) (hu : u 0 = 1) :
    Tendsto (fun w => (w - z 0) * simpleForm p z u w) (𝓝[≠] (z 0)) (𝓝 1) := by
  -- BEGIN PROOF
  let F (i : ℕ) (w : ℂ) := (w - z 0) * (u i / (w - z i))
  have hterm (i : ℕ) (hi : i ∈ Finset.range p) :
      Tendsto (F i) (𝓝[≠] (z 0)) (𝓝 (if i = 0 then (1 : ℂ) else 0)) := by
    by_cases h : i = 0
    · subst i
      simp only [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      have hnear : ∀ᶠ w in 𝓝[≠] (z 0), w ≠ z 0 := self_mem_nhdsWithin
      filter_upwards [hnear] with w hw
      change 1 = (w - z 0) * (u 0 / (w - z 0))
      rw [hu, one_div, mul_inv_cancel₀ (sub_ne_zero.mpr hw)]
    · have hne : z 0 ≠ z i := fun hz => h (hfirst i (Finset.mem_range.mp hi) hz.symm)
      have hcont : ContinuousAt (F i) (z 0) := by
        have hsub (a : ℂ) : ContinuousAt (fun w : ℂ => w - a) (z 0) :=
          continuousAt_id.sub continuousAt_const
        exact (hsub (z 0)).mul (continuousAt_const.div (hsub (z i)) (sub_ne_zero.mpr hne))
      have hzero : F i (z 0) = 0 := by simp [F]
      simpa only [if_neg h, hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun w => ∑ i ∈ Finset.range p, F i w) (𝓝[≠] (z 0))
      (𝓝 (∑ i ∈ Finset.range p, if i = 0 then (1 : ℂ) else 0)) :=
    tendsto_finsetSum _ hterm
  have hmem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp
  simpa only [simpleForm, Finset.mul_sum, Finset.sum_ite_eq', hmem, if_true, F] using hsum
  -- END PROOF

end LeanLibrary.PrimitiveParameter
