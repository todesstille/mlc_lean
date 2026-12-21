module

public import LeanLibrary.ComplexDynamics.CollarExtension.Slope

/-! Shrinking the argument gives an isotopy based at the derivative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CollarExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

open LeanLibrary.PlaneExtension LeanLibrary.AnalyticMotion
open LeanLibrary.InouShishikuraDomain LeanLibrary.ModelCollar LeanLibrary.ParabolicReturn
variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {t u r R : ℝ}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

/-- The diagonal definition matches the limiting map at t = 0. -/
def shrink (f : ℂ → ℂ) (t : ℝ) (z : ℂ) := z * dslope f 0 (t*z)

theorem shrink_zero (f : ℂ → ℂ) (t : ℝ) : shrink f t 0 = 0 := by simp [shrink]

theorem shrink_initial (f : ℂ → ℂ) (z : ℂ) : shrink f 0 z = z * deriv f 0 := by
  simp [shrink,dslope_same]

theorem scale (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    t * shrink f t z = f (t*z) - f 0 := by
  simpa only [sub_zero,smul_eq_mul,mul_assoc,shrink] using sub_smul_dslope f 0 (t*z)

theorem shrink_final (hf : f 0 = 0) (z : ℂ) : shrink f 1 z = f z := by
  simpa [hf] using scale f 1 z

theorem shrink_diff (f : ℂ → ℂ) (t : ℝ) (x y : ℂ) :
    shrink f t x - shrink f t y = (x-y)*dslope f (t*y) (t*x) := by
  by_cases ht : t = 0
  · simp [ht,shrink_initial,dslope_same,sub_mul]
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr ht)
  rw [mul_sub,scale,scale,sub_sub_sub_cancel_right,← mul_assoc,mul_sub]
  exact (sub_smul_dslope f (t*y) (t*x)).symm

theorem inward (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ closedBall (0:ℂ) r) (hr : r < R) :
    (t:ℂ)*x ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg ht.1]
  exact ((mul_le_of_le_one_left (norm_nonneg x) ht.2).trans (mem_closedBall_zero_iff.mp hx)).trans_lt hr

theorem shrink_inj (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r < R) : InjOn (shrink f t) (closedBall 0 r) := by
  intro x hx y hy he
  have hh := slope_nonzero isOpen_ball hf hi (inward ht hy hr) (inward ht hx hr)
  have he' := sub_eq_zero.mpr he
  rw [shrink_diff] at he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hh)

theorem shrink_bounded (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hr₀ : 0 < r)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r < R) :
    IsBounded (shrink f t '' closedBall 0 r) := by
  refine ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn ?_).isBounded
  intro x hx
  have hh : ContinuousAt (fun z : ℂ => dslope f 0 (t*z)) x :=
    slope_limit tendsto_const_nhds (continuousAt_const.mul continuousAt_id)
      (hf _ (mem_ball_self (hr₀.trans hr))) (hf _ (inward ht hx hr))
  exact (continuousAt_id.mul hh).continuousWithinAt

end LeanLibrary.CollarExtension
