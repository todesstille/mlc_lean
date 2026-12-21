module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem petal_limit {c a u : ℂ} {ν m : ℕ}
    (C : Chart c a u ν m) {W : ℂ} (hW : C.R < W.re)
    (hi : ∀ n : ℕ, W.re + (n : ℝ) / 2 ≤ (C.F^[n] W).re ∧
      C.ι (C.F^[n] W) = (quadraticMap c)^[m * n] (C.ι W)) :
    Tendsto (fun n : ℕ => (quadraticMap c)^[m * n] (C.ι W)) atTop (𝓝 a) := by
  -- BEGIN PROOF
  have hdiv : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (fun n : ℕ => ‖C.F^[n] W‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hi n).1.trans (Complex.re_le_norm _))
      (atTop.tendsto_atTop_add_const_left W.re hdiv)
  have hpos (n : ℕ) : 0 < (C.F^[n] W).re :=
    (add_pos_of_pos_of_nonneg (C.radius.trans hW) (by positivity : 0 ≤ (n : ℝ) / 2)).trans_le
      (hi n).1
  have hpow : Tendsto (fun n : ℕ => ‖C.F^[n] W‖ ^ (-C.ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop C.exponent).comp hnorm
  have hscaled : Tendsto (fun n : ℕ => ‖u‖ * ‖C.F^[n] W‖ ^ (-C.ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ‖u‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hscaled.congr fun n => ?_
  rw [← (hi n).2, C.size _ (hpos n)]
  -- END PROOF

end LeanLibrary.QuadraticContact
