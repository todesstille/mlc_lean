module

public import LeanLibrary.ComplexDynamics.ExteriorCone.Chart

/-! ExteriorCone — Disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCone

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
variable {c u : ℂ} {a s t δ : ℝ}

def point (a t δ : ℝ) : ℂ := 1 - ((t:ℂ) + δ*I) / ((a*t:ℝ):ℂ)
def size (a : ℝ) := 1 - 1/(2*a)

theorem radius (ha : 1 ≤ a) : 0 < size a ∧ size a < 1 := by
  have hp : 0 < a := by linarith
  unfold size
  refine ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

theorem point_bound (ha : 1 ≤ a) (ht : 0 < t)
    (hd : t^2 + δ^2 ≤ a*t^2) : ‖point a t δ‖ ≤ size a := by
  have hp : 0 < a := by linarith
  have he : point a t δ = ((1-1/a:ℝ):ℂ) + ((-(δ/(a*t)):ℝ):ℂ)*I := by
    simp only [point,ofReal_sub,ofReal_one,ofReal_neg,ofReal_div,ofReal_mul]
    field_simp [ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr ht.ne']
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (radius ha).1.le).mp
  rw [← Complex.normSq_eq_norm_sq,he,Complex.normSq_apply]
  simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
    mul_zero,mul_one,sub_zero,add_zero,zero_add,size]
  field_simp
  nlinarith

theorem evaluate (ha : 1 ≤ a) (ht : 0 < t) (u : ℂ) (δ : ℝ) :
    chart u (a*t) (point a t δ) = parameterRay (u*Complex.exp (-(δ:ℂ)*I)) t := by
  have hp : 0 < a := by linarith
  have he : ((a*t:ℝ):ℂ)*(point a t δ-1) = -(δ:ℂ)*I + (-t:ℝ) := by
    unfold point
    rw [ofReal_neg,sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (mul_pos hp ht).ne')]
    ring
  simp only [chart,comp_apply,coord,he,Complex.exp_add,parameterRay,radiusPoint,
    Complex.ofReal_exp,mul_assoc]

end LeanLibrary.ExteriorCone
