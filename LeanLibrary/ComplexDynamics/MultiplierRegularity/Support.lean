module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem support_of_pole {H : ℂ → ℂ} {P : Set ℂ} {a : ℂ}
    (hfin : P.Finite) (ha : AnalyticOnNhd ℂ H Pᶜ)
    (hlim : Tendsto (fun w => (w - a)^2 * H w) (𝓝[≠] a) (𝓝 1)) :
    UnboundedSupport H := by
  -- BEGIN PROOF
  intro M
  by_contra! hM
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hfin.isBounded
  let x : ℂ := ((1 + |M| + |R| : ℝ) : ℂ)
  have hxnorm : ‖x‖ = 1 + |M| + |R| := by
    rw [show x = ((1 + |M| + |R| : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hxM : M < ‖x‖ := by rw [hxnorm]; linarith [le_abs_self M, abs_nonneg R]
  have hxP : x ∈ Pᶜ := by
    intro hx
    have hlt := mem_ball_zero_iff.mp (hR hx)
    rw [hxnorm] at hlt
    linarith [le_abs_self R, abs_nonneg M]
  have hlocal : H =ᶠ[𝓝 x] fun _ ↦ 0 :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hxM).mono (fun w hw ↦ hM w hw)
  have hconn : IsPreconnected Pᶜ :=
    (hfin.countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hzero := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hxP hlocal
  have hnear : ∀ᶠ w in 𝓝 a, w ∈ (P \ {a})ᶜ :=
    (hfin.sdiff.isClosed.isOpen_compl).eventually_mem (by simp)
  have hne : ∀ᶠ w in 𝓝[≠] a, w ≠ a := self_mem_nhdsWithin
  have heq : (fun w ↦ (w - a)^2 * H w) =ᶠ[𝓝[≠] a] fun _ ↦ 0 := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hne] with w hw hwa
    have hwP : w ∈ Pᶜ := fun hmem ↦ hw ⟨hmem, by simpa using hwa⟩
    rw [hzero hwP, mul_zero]
  have he := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds heq
  exact one_ne_zero he
  -- END PROOF

end LeanLibrary.MultiplierRegularity
