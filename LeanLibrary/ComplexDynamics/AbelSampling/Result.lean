module

public import LeanLibrary.ComplexDynamics.AbelSampling.Compact

/-! Finite orbit data determine the inverse coordinate on a prescribed compact set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSampling

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {f g : ℂ → ℂ} {z w c : ℂ} {x r R B : ℝ} {n N : ℕ}

/-- The sample budget and tolerance depend only on the compact set, bound
and desired precision. Neither input map has to extend through the edge. -/
theorem finite_test {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ right)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (slab (M+2)) →
      (∀ z ∈ slab (M+2), ‖f z‖ ≤ B) →
      (∀ k : ℕ, k ≤ M → ‖f (k+2)‖ ≤ 1 / ((M:ℝ)+1)) →
      ∀ z ∈ K, ‖f z‖ < ε := by
  by_contra! h
  choose G ha hb hh z hz hlarge using h
  have hm (n : ℕ) : slab n ⊆ slab (n+2) := by
    intro w hw
    refine ⟨hw.1,lt_of_lt_of_le hw.2 ?_⟩
    gcongr
    omega
  have ht (k : ℕ) : Tendsto (fun n => G n (k+2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop k] with n hn using hh n k hn) hu
  obtain ⟨n,hn⟩ := (sample_compact hk hi (fun n => (ha n).mono (hm n))
    (fun n _ h => hb n _ (hm n h)) ht hε).exists
  exact (hlarge n).not_gt (hn _ (hz n))

end LeanLibrary.AbelSampling
