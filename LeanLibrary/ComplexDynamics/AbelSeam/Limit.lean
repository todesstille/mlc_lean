module

public import LeanLibrary.ComplexDynamics.AbelSeam.Iteration
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The locally uniform limit has a quantitative univalence estimate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

variable {G H : ℂ → ℂ} {R : ℂ} {ε ρ : ℝ}

def limit (G : ℂ → ℂ) (R z : ℂ) := limUnder atTop (fun n => picard G R n z)

theorem Small.geometric (s : Small G R ε ρ) (hz : z ∈ strip) (n : ℕ) :
    dist (picard G R n z) (picard G R (n+1) z) ≤ weight z*(1/2:ℝ)^n := by
  rw [dist_comm,dist_eq_norm,mul_comm]
  exact s.increments n hz

theorem Small.tendsto (s : Small G R ε ρ) (hz : z ∈ strip) :
    Tendsto (fun n => picard G R n z) atTop (𝓝 (limit G R z)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ) < 1) (s.geometric hz)))

theorem Small.tail (s : Small G R ε ρ) (hz : z ∈ strip) (n : ℕ) :
    dist (picard G R n z) (limit G R z) ≤ weight z*(1/2:ℝ)^n / (1-1/2) :=
  dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ) < 1) (s.geometric hz) (s.tendsto hz) n

theorem tail_small (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * (1/2:ℝ)^n / (1-1/2) < δ := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul C).div_const (1-1/2)
  rw [mul_zero,zero_div] at ht
  exact ht.eventually (gt_mem_nhds hd)

theorem Small.uniform (s : Small G R ε ρ) :
    TendstoLocallyUniformlyOn (picard G R) (limit G R) atTop strip := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun δ hd z hz => ?_
  have hw : Continuous weight := by unfold weight; fun_prop
  refine ⟨{x | weight x < weight z+1} ∩ strip,
    inter_mem (mem_nhdsWithin_of_mem_nhds (hw.continuousAt (gt_mem_nhds (by linarith))))
      self_mem_nhdsWithin,?_⟩
  filter_upwards [tail_small (weight z+1) hd] with n hn
  rintro w ⟨hw',hs⟩
  rw [dist_comm]
  exact (s.tail hs n).trans_lt (lt_of_le_of_lt (by
    gcongr; exact le_of_lt hw') hn)

theorem Small.correction (s : Small G R ε ρ) : Correction (limit G R) ρ := by
  have hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (picard G R n) strip :=
    Eventually.of_forall fun n => (s.iterates n).analytic.differentiableOn
  exact ⟨(s.uniform.differentiableOn hf strip_open).analyticOnNhd strip_open,
    fun z hz => le_of_tendsto (s.tendsto hz).norm (Eventually.of_forall
      fun n => (s.iterates n).growth z hz),
    fun z hz => le_of_tendsto ((s.uniform.deriv hf strip_open).tendsto_at hz).norm
      (Eventually.of_forall fun n => (s.iterates n).slope z hz)⟩

theorem Small.jump_equation (s : Small G R ε ρ) (hz : z ∈ seam) :
    limit G R (z+1) - limit G R z = G (chart R (limit G R) z) := by
  obtain ⟨hl,hr⟩ := seam_strip hz
  have ht := ((s.tendsto hr).sub (s.tendsto hl)).comp (tendsto_add_atTop_nat 1)
  have hc := (s.regular z hz _ (s.correction.mem R hl)).1.continuousAt
  have hu := hc.tendsto.comp (tendsto_const_nhds.add (s.tendsto hl))
  exact tendsto_nhds_unique_of_eventuallyEq ht hu (Eventually.of_forall
    fun n => (s.data (s.iterates n)).solve_diff hz)

theorem Small.normalized (s : Small G R ε ρ) : limit G R midpoint = 0 := by
  have hm : midpoint ∈ middle := by norm_num [middle,midpoint]
  have hs : midpoint ∈ strip := by norm_num [strip,midpoint]
  refine tendsto_nhds_unique_of_eventuallyEq (s.tendsto hs) tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)
  cases n with
  | zero => rfl
  | succ n => exact ((s.data (s.iterates n)).solve_middle hm).trans (center_midpoint _)

theorem Correction.chord (h : Correction H ρ) (R : ℂ) (hz : z ∈ strip) (hw : w ∈ strip) :
    ‖(chart R H z - chart R H w) - (z-w)‖ ≤ ρ*‖z-w‖ := by
  rw [show (chart R H z - chart R H w) - (z-w) = H z - H w by unfold chart; ring]
  exact strip_convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => (h.analytic _ hx).differentiableAt) h.slope hw hz

theorem Correction.lower (h : Correction H ρ) (R : ℂ) (hz : z ∈ strip) (hw : w ∈ strip) :
    (1-ρ)*‖z-w‖ ≤ ‖chart R H z - chart R H w‖ := by
  linarith [h.chord R hz hw,norm_sub_norm_le (z-w) (chart R H z - chart R H w),
    norm_sub_rev (z-w) (chart R H z - chart R H w)]

theorem Correction.inj (h : Correction H ρ) (R : ℂ) (hp : ρ < 1) : InjOn (chart R H) strip := by
  intro z hz w hw he
  by_contra hn
  have hl := h.lower R hz hw
  rw [he,sub_self,norm_zero] at hl
  exact not_lt.mpr hl (mul_pos (sub_pos.mpr hp) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

/-- The parameter is the input of the map conjugated to unit translation. -/
def inverseAbel (G : ℂ → ℂ) (R : ℂ) := chart R (limit G R)

theorem Small.equation (s : Small G R ε ρ) (hz : z ∈ seam) :
    inverseAbel G R (z+1) = inverseAbel G R z + 1 + G (inverseAbel G R z) := by
  unfold inverseAbel
  rw [← s.jump_equation hz]
  unfold chart
  ring

end LeanLibrary.AbelSeam
