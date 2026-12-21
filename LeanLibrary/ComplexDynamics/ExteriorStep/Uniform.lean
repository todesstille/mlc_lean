module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Quadratic

/-! Uniform displacement bounds in both the cubic and quadratic cases. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

open LeanLibrary.NearParabolicFamily
variable {e : ℂ} {s : ℝ}

theorem common_near (hf : f ∈ baseClass) (he : Direction e)
    (hz : 12.5 ≤ (z * conj e).re) :
    ∃ a : ℝ, 6.75 ≤ a ∧ a ≤ 9.82 ∧
      ‖F f z - z - (a + (3.46:ℂ) * conj e)‖ ≤ a - 3.29 := by
  rcases hf with rfl | ⟨φ,hφ,h⟩
  · have hb := quad_near he hz
    refine ⟨6.75,by norm_num,by norm_num,?_⟩
    rw [quad_eq (by linarith [proj_norm e he.unit z]),quad]
    rw [show z + 6.75 + 45.5625 / (z - 6.75) - z - (↑(6.75:ℝ) + 3.46 * conj e) =
      45.5625 / (z - 6.75) - 3.46 * conj e by push_cast; ring]
    linarith
  · refine ⟨9.82,by norm_num,le_rfl,?_⟩
    have hh := near_disk (f := f) (φ := φ) ⟨hφ,h⟩ he hz
    have ha : (↑(9.82:ℝ) + 3.46 * conj e) = center e 3.46 := by norm_num [center]
    rw [ha]
    linarith

theorem advance (hf : f ∈ baseClass) (he : Direction e)
    (hz : 12.5 ≤ (z * conj e).re) :
    (z * conj e).re + 3.6 ≤ (F f z * conj e).re ∧
    z.re + 6 ≤ (F f z).re ∧ ‖F f z - z‖ ≤ 20 := by
  obtain ⟨a,ha,hb,hc⟩ := common_near hf he hz
  let p := (a:ℂ) + 3.46 * conj e
  have hn : ‖p - (F f z - z)‖ ≤ a - 3.29 := (norm_sub_rev _ _).trans_le hc
  have ht := (proj_norm e he.unit _).trans hn
  have hp : (p * conj e).re = a * e.re + 3.46 * (conj e * conj e).re := by
    unfold p
    rw [add_mul,mul_assoc (3.46:ℂ)]
    norm_num
  rw [sub_mul,sub_re,hp,sub_mul,sub_re] at ht
  have hk := (re_le_norm _).trans hn
  have hk' : p.re = a + 3.46 * e.re := by norm_num [p]
  rw [sub_re,hk',sub_re] at hk
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left he.lo (by linarith : 0 ≤ a),(double_proj he).1]
  · linarith [he.lo]
  · have hu : ‖p‖ ≤ a + 3.46 := by
      unfold p
      refine (norm_add_le _ _).trans ?_
      rw [norm_real,Real.norm_of_nonneg (by linarith), norm_mul, norm_conj, he.unit]
      norm_num
    have hh := norm_le_norm_sub_add (F f z-z) p
    rw [norm_sub_rev _ p] at hh
    linarith

theorem common_far (hf : f ∈ baseClass) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) :
    ∃ a : ℝ, 0.75 ≤ a ∧ a ≤ 1 ∧ ‖F f z - z - a * center e 1.36‖ ≤ a * 3.732 := by
  rcases hf with rfl | ⟨φ,hφ,h⟩
  · have hb := quad_far he hz
    refine ⟨0.75,by norm_num,by norm_num,?_⟩
    rw [quad_eq (by linarith [proj_norm e he.unit z]),quad]
    rw [show z + 6.75 + 45.5625 / (z - 6.75) - z - ↑(0.75:ℝ) * center e 1.36 =
      (45.5625 / (z - 6.75) - 1.30 * conj e) + 0.28 * conj e - 0.615 by
        unfold center;push_cast;ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_mul, norm_conj, he.unit, show ‖(0.28:ℂ)‖ = 0.28 by norm_num,
      show ‖(0.615:ℂ)‖ = 0.615 by norm_num]
    linarith
  · refine ⟨1,by norm_num,le_rfl,?_⟩
    rw [ofReal_one,one_mul,one_mul]
    exact far_disk ⟨hφ,h⟩ he hz

theorem common_deriv (hf : f ∈ baseClass) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) : ‖1 - deriv (F f) z‖ ≤ 0.16 := by
  rcases hf with rfl | ⟨φ,hφ,h⟩
  · exact quad_deriv he hz
  · exact F_deep_deriv ⟨hφ,h⟩ he hz

theorem common_inj (hf : f ∈ baseClass) (he : Direction e) :
    InjOn (F f) {z : ℂ | 12.5 ≤ (z * conj e).re} := by
  rcases hf with rfl | ⟨φ,hφ,h⟩
  · exact quad_inj he
  · exact F_inj ⟨hφ,h⟩ he

theorem common_analytic (hf : f ∈ baseClass) (hz : 12.5 < ‖z‖) : AnalyticAt ℂ (F f) z := by
  rcases hf with rfl | ⟨φ,hφ,h⟩
  · exact (quad_regular (by linarith)).1
  · exact F_analytic ⟨hφ,h⟩ hz

end LeanLibrary.ExteriorStep
