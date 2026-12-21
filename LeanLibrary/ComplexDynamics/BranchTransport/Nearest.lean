module

public import LeanLibrary.ComplexDynamics.BranchTransport.Vertex

/-! The marked critical lift agrees with the nearest-root rule, including the vertex. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BranchTransport

open LeanLibrary.AnalyticMotion
open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem compare_chords (ha : AnalyticAt ℂ u c) (hd : deriv u c ≠ 0) :
    ∃ r > 0, ∀ x ∈ ball c r, ∀ y ∈ ball c r, ∀ z ∈ ball c r,
      dist y x ≤ dist z x → ‖u y-u x‖ ≤ 3*‖u z-u x‖ := by
  obtain ⟨r,hr,hb⟩ := (stationary ha).chords
    (div_pos (norm_pos_iff.mpr hd) (by norm_num : (0:ℝ)<2))
  obtain ⟨_,h⟩ := hb.exists
  refine ⟨r,hr,?_⟩
  intro x hx y hy z hz ht
  rw [dist_eq_norm,dist_eq_norm] at ht
  have hh := norm_le_norm_sub_add (u y-u x) (deriv u c*(y-x))
  have hl := norm_le_norm_sub_add (deriv u c*(z-x)) (u z-u x)
  rw [norm_mul] at hh
  rw [norm_mul,norm_sub_rev (deriv u c*(z-x))] at hl
  linarith [h x hx y hy,h x hx z hz,mul_le_mul_of_nonneg_left ht (norm_nonneg (deriv u c))]

theorem Fold.select (b : Fold f c u v) :
    ∃ r > 0, ∀ x ∈ ball c r, ∀ z ∈ ball c r,
      ‖u z-u x‖ ≤ ‖u x‖/4 → first f x (f z) = z := by
  obtain ⟨r,hr,h⟩ := compare_chords b.analytic b.regular
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (b.left.and b.equation)
  let t := min r s / 4
  have ht : 0 < t := by unfold t;positivity
  have hr' : 3*t < r := by unfold t;linarith [min_le_left r s]
  have hs' : 3*t < s := by unfold t;linarith [min_le_right r s]
  refine ⟨t,ht,?_⟩
  intro x hx z hz he
  apply first_eq rfl
  intro y hy hd
  have ht' : dist y c < 3*t := by
    linarith [dist_triangle y x c,dist_triangle_right z x c,mem_ball.mp hx,mem_ball.mp hz]
  have hc := h x (ball_subset_ball (by linarith) hx) y (mem_ball.mpr (ht'.trans hr'))
    z (ball_subset_ball (by linarith) hz) hd
  obtain ⟨hy₁,hy₂⟩ := hh (mem_ball.mpr (ht'.trans hs'))
  obtain ⟨hz₁,hz₂⟩ := hh (ball_subset_ball (by linarith) hz)
  rw [hy,hz₂] at hy₂
  have hu : u y = u z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy₂.symm with hu|hu
    · exact hu
    have H := norm_add_le (u y-u x) (u z-u x)
    rw [show u y-u x+(u z-u x) = -(2*u x) by rw [hu];ring,norm_neg,norm_mul,Complex.norm_two] at H
    have h₀ : u z-u x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (u z-u x)])
    have h₁ : u y-u x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (u y-u x)])
    exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₀).symm
  exact hy₁.symm.trans ((congrArg v hu).trans hz₁)

theorem vertex_move (ha : AnalyticAt ℂ f c) (hd : deriv f c = 0)
    (ht : deriv (deriv f) c ≠ 0)
    (h : Moves F id (f c)) (hc : ∀ᶠ n in atTop, F n (f c) = f c) :
    Moves (regular f F) id c ∧
      ∀ᶠ p in along c, f (regular f F p.1 p.2) = F p.1 (f p.2) := by
  obtain ⟨u,v,b⟩ := fold_exists ha hd ht
  obtain ⟨r,hr,hb⟩ := b.select
  obtain ⟨hm,he⟩ := b.at_vertex ha h hc
  let G (n : ℕ) (z : ℂ) := Complex.sqrt (dslope (F n) (f c) (f z))
  have hg : Joint G c 1 := by
    have H := h.divided.limit
    have hs : ContinuousAt Complex.sqrt 1 :=
      (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ one_mem_slitPlane).continuousAt
    have hh := Tendsto.comp H ((stationary ha).limit.pair)
    simp only [dslope_same,deriv_id] at hh
    have h₀ := hs.tendsto.comp hh
    rw [sqrt_one] at h₀
    exact h₀
  have hp := Metric.tendsto_nhds.mp hg (1/4) (by norm_num)
  have hy : ∀ᶠ p in along c, u (bend f u v c F p.1 p.2) = u p.2 * G p.1 p.2 := by
    have h₀ := (b.analytic.continuousAt.tendsto.comp point_limit).mul (show Tendsto _ _ _ from hg)
    rw [b.center,zero_mul] at h₀
    exact h₀.eventually b.right
  have hx : ∀ᶠ z in 𝓝 c, z ∈ ball c r := ball_mem_nhds _ hr
  have eq : ∀ᶠ p in along c, regular f F p.1 p.2 = bend f u v c F p.1 p.2 := by
    filter_upwards [point_limit.eventually hx,Tendsto.eventually hm.limit hx,he,hp,hy]
      with p hx' hz' hf hs hu
    unfold regular
    rw [← hf]
    apply hb _ hx' _ hz'
    rw [hu,← mul_sub_one,norm_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hs.le) (norm_nonneg _)
  exact ⟨hm.replace eq,(eq.and he).mono fun _ hv => by rw [hv.1,hv.2]⟩

end LeanLibrary.BranchTransport
