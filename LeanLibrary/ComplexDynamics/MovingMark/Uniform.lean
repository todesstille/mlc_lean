module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Result

/-! Locally uniform convergence in the parameter from a common range bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingMark

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.CriticalTransit LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {F H : ℂ → ℂ → ℂ} {U V : Set ℂ} {p q : ℂ} {y b : ℂ → ℂ} {M : ℝ}

structure Bounded (F : ℂ → ℂ → ℂ) (U V : Set ℂ) (M : ℝ) : Prop where
  parameters : IsOpen U
  domain : IsOpen V
  horizontal : ∀ p ∈ U, AnalyticOnNhd ℂ (F p) V
  vertical : ∀ z ∈ V, AnalyticOnNhd ℂ (fun p => F p z) U
  bound : ∀ p ∈ U, ∀ z ∈ V, ‖F p z‖ ≤ M

theorem Bounded.uniform (m : Bounded F U V M) (hp : p ∈ U) :
    TendstoLocallyUniformlyOn F (F p) (𝓝 p) V := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (m.parameters.mem_nhds hp)
  have he : 0 < r/2 := by positivity
  have hs : ball p (r/2) ⊆ U := (ball_subset_ball (by linarith : r/2 ≤ r)).trans hu
  have hd (x : ℂ) (hx : x ∈ V) (q : ℂ) (hq : q ∈ ball p (r/2)) :
      ‖deriv (fun u => F u x) q‖ ≤ M/(r/2) := by
    have hc : closedBall q (r/2) ⊆ U := by
      intro w hw
      apply hu
      exact mem_ball.mpr (by linarith [mem_ball.mp hq,mem_closedBall.mp hw,dist_triangle w q p])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he
      ((m.vertical x hx).differentiableOn.diffContOnCl_ball hc)
      (fun _ hw => m.bound _ (hc (sphere_subset_closedBall hw)) x hx)
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ⟨V,self_mem_nhdsWithin,?_⟩
  have ht : Tendsto (fun u => M/(r/2) * ‖u-p‖) (𝓝 p) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 p)).sub_const p).norm.const_mul (M/(r/2))
  filter_upwards [ht.eventually (gt_mem_nhds hε),ball_mem_nhds p he] with q hq hq'
  intro w hw
  rw [dist_comm,dist_eq_norm]
  exact ((convex_ball p (r/2)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hb => (m.vertical w hw _ (hs hb)).differentiableAt) (hd w hw)
    (mem_ball_self he) hq').trans_lt hq

theorem Bounded.uniform_deriv (m : Bounded F U V M) (hp : p ∈ U) :
    TendstoLocallyUniformlyOn (deriv ∘ F) (deriv (F p)) (𝓝 p) V :=
  (m.uniform hp).deriv (eventually_of_mem (m.parameters.mem_nhds hp)
    fun _ hq => (m.horizontal _ hq).differentiableOn) m.domain

theorem slope_bound (hr : 0 < r) (ha : AnalyticOnNhd ℂ f (ball x r))
    (hd : ∀ w ∈ ball x r, ‖deriv f w - z‖ ≤ ε) (hw : w ∈ ball x r) :
    ‖dslope f x w-z‖ ≤ ε := by
  by_cases hn : w = x
  · rw [hn,dslope_same]; exact hd _ (mem_ball_self hr)
  have he (v : ℂ) (hv : v ∈ ball x r) : HasDerivAt (fun u => f u-z*u) (deriv f v-z) v :=
    (ha v hv).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const_mul z)
  have ht := (convex_ball x r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hv => (he _ hv).hasDerivWithinAt) hd (mem_ball_self hr) hw
  rw [dslope_of_ne _ hn,slope_def_field,div_sub' (sub_ne_zero.mpr hn),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  convert ht using 2
  ring

theorem Bounded.slopes (m : Bounded F U V M) (hp : p ∈ U) (hx : x ∈ V)
    (hy : Tendsto y (𝓝 p) (𝓝 x)) :
    Tendsto (fun q => dslope (F q) x (y q)) (𝓝 p) (𝓝 (deriv (F p) x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd := (m.horizontal _ hp).deriv _ hx
  obtain ⟨S,hs,hh⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
    (m.uniform_deriv hp) (ε/4) (by positivity) x hx
  rw [m.domain.nhdsWithin_eq hx] at hs
  have he := hd.continuousAt.preimage_mem_nhds (ball_mem_nhds (deriv (F p) x)
    (by positivity : 0 < ε/4))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hs he) (m.domain.mem_nhds hx))
  filter_upwards [hh,m.parameters.mem_nhds hp,hy.eventually (ball_mem_nhds x hr)] with q hq hq' hy'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (slope_bound hr ((m.horizontal _ hq').mono (hu.trans inter_subset_right))
    (ε := ε/2) ?_ hy') (by linarith)
  intro w hw
  obtain ⟨⟨hs',ht⟩,_⟩ := hu hw
  have hl := hq w hs'
  rw [comp_apply,dist_comm] at hl
  rw [← dist_eq_norm]
  exact (dist_triangle _ (deriv (F p) w) _).trans (by linarith [mem_ball.mp ht])

end LeanLibrary.MovingMark
