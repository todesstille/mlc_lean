module

public import LeanLibrary.ComplexDynamics.EscapePaths.RightInverse

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

local notation "east" => Filter.comap Complex.re atTop
variable {A q X Y L : ℂ → ℂ} {f : ℕ → J → ℂ} {p₀ : J → ℂ} {m : ℕ → ℤ}

structure LocalLog (A : ℂ → ℂ) (v : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  hol : AnalyticOnNhd ℂ A (closedBall v R)
  right : ∀ z ∈ closedBall v R, target (A z) = z

theorem local_log (hv : v ≠ 0) : ∃ A R, LocalLog A v R := by
  have hn := norm_pos_iff.mpr hv
  obtain ⟨B,hB,_,he⟩ := lift_turn isOpen_ball (convex_ball v ‖v‖)
    (g := id) (fun _ _ => analyticAt_id)
    (fun z hz h => by
      change z = 0 at h
      simp [h] at hz)
    (mem_ball_self hn) (HornContinuation.projects hv)
  have hc := closedBall_subset_ball (x := v) (half_lt_self hn)
  refine ⟨fun z => -B z,_,half_pos hn,fun z hz => (hB z (hc hz)).neg,?_⟩
  intro z hz
  rw [target,neg_neg,he z (hc hz)]; rfl

theorem target_div (u w : ℂ) : target (u-w) = target u / target w := by
  rw [target,target,target,neg_sub',turn,turn,turn,mul_sub,Complex.exp_sub]

theorem target_shift (u : ℂ) (m : ℤ) : target (u+m) = target u := by
  have h : turn (-(m:ℂ)) = 1 := turn_one_iff.mpr ⟨-m,by push_cast; rfl⟩
  unfold turn at h
  rw [target,target,neg_add,turn,turn,mul_add,Complex.exp_add,h,mul_one]

theorem target_diff (h : target u = target w) : ∃ m : ℤ, u = w + m := by
  have he : turn (u-w) = 1 := by
    have H := target_div w u
    rw [h,div_self (show target w ≠ 0 from Complex.exp_ne_zero _),target,neg_sub] at H
    exact H
  obtain ⟨m,hm⟩ := turn_one_iff.mp he
  exact ⟨m,by rw [← hm]; ring⟩

theorem LocalLog.far (h : LocalLog A v R) (hp : Continuous p₀)
    (hm : Tendsto (fun n => (m n : ℝ)) atTop atTop) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ t, ∀ w ∈ closedBall v R, p₀ t + m n - A w ∈ far r := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn h.hol.continuousOn
  filter_upwards [hm.eventually (eventually_gt_atTop (r+B+C))] with n hn t w hw
  change r < (p₀ t + m n - A w).re
  rw [sub_re,add_re,intCast_re]
  linarith [(abs_le.mp (abs_re_le_norm (p₀ t))).1,hB t (mem_univ t),re_le_norm (A w),hC _ hw]

end LeanLibrary.EscapePaths
