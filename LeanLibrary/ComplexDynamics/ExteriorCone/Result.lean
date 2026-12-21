module

public import LeanLibrary.ComplexDynamics.ExteriorCone.Disk

/-! ExteriorCone — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCone

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
variable {c u : ℂ} {a s t δ : ℝ}

def factor (a : ℝ) : ℝ := 1+14/(1-size a)^2

theorem positive (a : ℝ) : 0 < factor a := by unfold factor; positivity

theorem bound (hu : ‖u‖ = 1) (ha : 1 ≤ a) (ht : 0 < t) (hs : a*t ≤ 1)
    (hc : c ∈ mandelbrotSet) (hd : t^2 + δ^2 ≤ a*t^2) :
    dist (parameterRay (u*Complex.exp (-(δ:ℂ)*I)) t) c ≤
      factor a ^ 2 * dist (parameterRay u t) c := by
  have hp := mul_pos (lt_of_lt_of_le zero_lt_one ha) ht
  obtain ⟨hf,hi⟩ := univalent hu hp hs
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (hf _ (show (0:ℂ) ∈ disk from mem_ball_self zero_lt_one))).mp
      ⟨_,ball_mem_nhds _ zero_lt_one,hi⟩
  have ho : ∀ z ∈ disk, chart u (a*t) z ≠ c :=
    fun z hz he => (mandel_maps (maps hu hp hz)) (show chart u (a*t) z ∈ mandelbrotSet
      by rwa [he])
  have hy := point_bound ha ht hd
  have hx := point_bound (δ := 0) ha ht (by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t)])
  have h₀ : chart u (a*t) (point a t 0) = parameterRay u t := by
    simpa using evaluate ha ht u 0
  have h₁ := (radius ha).2
  rw [dist_eq_norm,dist_eq_norm,← evaluate ha ht,← h₀,sq,mul_assoc]
  refine (two_points hf hi hn ho (mem_ball_zero_iff.mpr (hx.trans_lt h₁))
    (mem_ball_zero_iff.mpr (hy.trans_lt h₁))).trans ?_
  exact mul_le_mul (loss_bound h₁ hy)
    (mul_le_mul_of_nonneg_right (loss_bound h₁ hx) (norm_nonneg _))
    (mul_nonneg (loss_pos _).le (norm_nonneg _)) (positive a).le

end LeanLibrary.ExteriorCone
