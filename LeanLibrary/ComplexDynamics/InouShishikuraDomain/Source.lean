module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem source_mem : sourcePoint ∈ domainV := by
  -- BEGIN PROOF
  let x : ℝ := 5 + Real.sqrt 24
  let w : ℂ := x
  have hx : 5 ≤ x := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hratio : 1 < (x + 0.18) / 1.24 := by
    apply (lt_div_iff₀ (by norm_num)).mpr
    linarith
  have hsquare : 1 < ((x + 0.18) / 1.24) ^ 2 := by
    simpa only [one_pow] using (sq_lt_sq₀ zero_le_one (zero_le_one.trans hratio.le)).mpr hratio
  have hwExt : w ∈ ellipseᶜ := by
    intro hw
    have hel : ((x + 0.18) / 1.24) ^ 2 ≤ 1 := by simpa [ellipse, w] using hw
    exact (not_lt_of_ge hel) hsquare
  have hreal : (1 + x) ^ 2 = 12 * x := by
    dsimp only [x]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
  have heq : (1 + w) ^ 2 = 12 * w := by
    simpa only [w, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg (fun t : ℝ => (t : ℂ)) hreal
  have hwne : w ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine Set.mem_insert_of_mem _ ⟨w, hwExt, ?_⟩
  rw [L, heq, sourcePoint]
  field_simp [hwne]
  norm_num
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
