module

public import LeanLibrary.ComplexDynamics.AbelSeam.Bounds

/-! Iteration for the inverse Abel coordinate on one fundamental strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

variable {G H K : ℂ → ℂ} {R : ℂ} {ε ρ : ℝ}

/-- Control on disks of radius proportional to the distance from the origin. -/
structure Small (G : ℂ → ℂ) (R : ℂ) (ε ρ : ℝ) : Prop where
  size : 0 ≤ ε
  radius : ρ ≤ 1/2
  budget : cost * ε ≤ ρ
  regular : ∀ z ∈ seam, ∀ w ∈ closedBall (R+z) (ρ*weight z),
    AnalyticAt ℂ G w ∧ ‖G w‖ ≤ ε ∧ ‖deriv G w‖ ≤ ε / weight z

structure Correction (H : ℂ → ℂ) (ρ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ H strip
  growth : ∀ z ∈ strip, ‖H z‖ ≤ ρ*weight z
  slope : ∀ z ∈ strip, ‖deriv H z‖ ≤ ρ

def chart (R : ℂ) (H : ℂ → ℂ) (z : ℂ) := R+z+H z

def step (G : ℂ → ℂ) (R : ℂ) (H : ℂ → ℂ) := solve (G ∘ chart R H)

theorem Small.nonneg (s : Small G R ε ρ) : 0 ≤ ρ :=
  (mul_nonneg cost_pos.le s.size).trans s.budget

theorem Correction.mem (h : Correction H ρ) (R : ℂ) (hz : z ∈ strip) :
    chart R H z ∈ closedBall (R+z) (ρ*weight z) := by
  simpa only [mem_closedBall,dist_eq_norm,chart,add_sub_cancel_left] using! h.growth z hz

theorem Correction.chart_deriv (h : Correction H ρ) (R : ℂ) (hz : z ∈ strip) :
    HasDerivAt (chart R H) (1+deriv H z) z :=
  ((hasDerivAt_id' z).const_add R).add (h.analytic z hz).differentiableAt.hasDerivAt

theorem Small.data (s : Small G R ε ρ) (h : Correction H ρ) :
    Data (G ∘ chart R H) ε := by
  constructor
  · intro z hz
    have hm := (seam_strip hz).1
    exact (s.regular z hz _ (h.mem R hm)).1.comp
      ((analyticAt_const.add analyticAt_id).add (h.analytic _ hm))
  exact fun z hz => (s.regular z hz _ (h.mem R (seam_strip hz).1)).2.1

theorem Small.data_deriv (s : Small G R ε ρ) (h : Correction H ρ) (hz : z ∈ seam) :
    ‖deriv (G ∘ chart R H) z‖ ≤ 2*ε := by
  have hm := (seam_strip hz).1
  obtain ⟨ha,_,hd⟩ := s.regular z hz _ (h.mem R hm)
  rw [(ha.differentiableAt.hasDerivAt.comp z (h.chart_deriv R hm)).deriv,norm_mul,mul_comm 2]
  exact mul_le_mul (hd.trans (div_le_self s.size (weight_ge _)))
    ((norm_add_le _ _).trans (by rw [norm_one]; linarith [s.radius,h.slope _ hm]))
    (norm_nonneg _) s.size

theorem Small.improve (s : Small G R ε ρ) (h : Correction H ρ) :
    Correction (step G R H) ρ := by
  have hd := s.data h
  have he {w : ℂ} (hw : w ∈ strip) := hd.solve_estimate (fun _ hx => s.data_deriv h hx) hw
  refine ⟨DifferentiableOn.analyticOnNhd (fun _ hz => (he hz).1.differentiableWithinAt) strip_open,
    fun _ hz => (hd.solve_bound hz).trans (mul_le_mul_of_nonneg_right s.budget (weight_pos _).le),?_⟩
  intro z hz
  exact (he hz).2.trans (le_trans (by unfold cost; nlinarith [factor_nonneg,s.size]) s.budget)

def picard (G : ℂ → ℂ) (R : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => step G R (picard G R n)

theorem Small.iterates (s : Small G R ε ρ) (n : ℕ) : Correction (picard G R n) ρ := by
  induction n with
  | zero =>
    simp only [picard]
    exact ⟨fun _ _ => analyticAt_const,fun z _ => by simpa using mul_nonneg s.nonneg (weight_pos z).le,
      fun _ _ => by simpa using s.nonneg⟩
  | succ n ih => exact s.improve ih

theorem Small.data_sub (s : Small G R ε ρ) (h : Correction H ρ) (k : Correction K ρ)
    (hu : ∀ z ∈ strip, ‖H z - K z‖ ≤ M*weight z) :
    Data (fun z => G (chart R H z) - G (chart R K z)) (ε*M) := by
  refine ⟨((s.data h).sub (s.data k)).analytic,?_⟩
  intro z hz
  have hm := (seam_strip hz).1
  have he := (convex_closedBall (R+z) (ρ*weight z)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => (s.regular z hz _ hw).1.differentiableAt)
    (fun _ hw => (s.regular z hz _ hw).2.2) (k.mem R hm) (h.mem R hm)
  simp only [chart,add_sub_add_left_eq_sub] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hu z hm) (div_nonneg s.size (weight_pos z).le)).trans ?_)
  rw [mul_comm M,← mul_assoc,div_mul_cancel₀ _ (weight_pos z).ne']

theorem Small.step_sub (s : Small G R ε ρ) (h : Correction H ρ) (k : Correction K ρ)
    (hu : ∀ z ∈ strip, ‖H z - K z‖ ≤ M*weight z) (hp : 0 ≤ M) (hz : z ∈ strip) :
    ‖step G R H z - step G R K z‖ ≤ (1/2)*M*weight z := by
  rw [step,step,← (s.data h).solve_sub (s.data k) hz]
  refine ((s.data_sub h k hu).solve_bound hz).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s.budget.trans s.radius) hp)
    (weight_pos _).le

theorem Small.increments (s : Small G R ε ρ) (n : ℕ) (hz : z ∈ strip) :
    ‖picard G R (n+1) z - picard G R n z‖ ≤ (1/2:ℝ)^n*weight z := by
  induction n generalizing z with
  | zero =>
    rw [show picard G R 0 z = 0 from rfl,sub_zero,pow_zero]
    exact ((s.iterates 1).growth z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [s.radius]) (weight_pos _).le)
  | succ n ih =>
    rw [pow_succ']
    exact s.step_sub (s.iterates (n+1)) (s.iterates n) (fun _ hx => ih hx) (by positivity) hz

end LeanLibrary.AbelSeam
