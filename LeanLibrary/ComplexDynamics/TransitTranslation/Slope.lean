module

public import LeanLibrary.ComplexDynamics.TransitTranslation.Flat

/-! TransitTranslation — Slope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitTranslation

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

variable {L : Ultrafilter ℕ}

theorem derivative (hl : (L : Filter ℕ) ≤ atTop) (he : 0 < ε) (hs : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0:ℂ) ((n:ℝ)/4),
      DifferentiableAt ℂ (raw L n) z ∧ ‖deriv (raw L n) z - 1‖ ≤ ε := by
  filter_upwards [flat hl (show 0 < ε/4 by positivity) (by linarith),
    eventually_gt_atTop 0] with n hn hn'
  intro z hz
  let f := fun t => raw L n t - (t-(n:ℂ))
  have hd : AnalyticOnNhd ℂ f (closedBall 0 ((n:ℝ)/2)) := fun t ht =>
    (raw_analytic hl (hn t ht).1).fun_sub (analyticAt_id.fun_sub analyticAt_const)
  have hc : closedBall z ((n:ℝ)/4) ⊆ closedBall (0:ℂ) ((n:ℝ)/2) := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hz,mem_closedBall.mp hw,dist_triangle w z (0:ℂ)])
  have hz' := hc (mem_closedBall_self (by positivity))
  have ha := (raw_analytic hl (hn z hz').1).differentiableAt
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < (n:ℝ)/4 by positivity) (hd.differentiableOn.diffContOnCl_ball hc)
    (C := (n:ℝ)*(ε/4)) (fun w hw => (hn w (hc (sphere_subset_closedBall hw))).2)
  have he' : deriv f z = deriv (raw L n) z - 1 :=
    (ha.hasDerivAt.sub ((hasDerivAt_id' z).sub_const (n:ℂ))).deriv
  rw [he',show (n:ℝ)*(ε/4)/(n/4) = ε by field_simp] at hh
  exact ⟨ha,hh⟩

theorem difference (hl : (L : Filter ℕ) ≤ atTop) (x y : ℂ) :
    Tendsto (fun n => raw L n x - raw L n y) atTop (𝓝 (x-y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min (1:ℝ) (ε/(‖x-y‖+1))
  have hd : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [derivative hl hd (min_le_left _ _),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*(‖x‖+‖y‖)))] with n hn h
  have hx : x ∈ closedBall (0:ℂ) ((n:ℝ)/4) :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg y])
  have hy : y ∈ closedBall (0:ℂ) ((n:ℝ)/4) :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg x])
  have hh := (convex_closedBall (0:ℂ) ((n:ℝ)/4)).norm_image_sub_le_of_norm_deriv_le
    (f := fun z => raw L n z-z)
    (fun z hz => (hn z hz).1.sub differentiableAt_id) (C := δ) (fun z hz => by
      rw [show deriv (fun w => raw L n w - w) z = deriv (raw L n) z - 1 from
        ((hn z hz).1.hasDerivAt.sub (hasDerivAt_id' z)).deriv]
      exact (hn z hz).2) hy hx
  rw [dist_eq_norm,show raw L n x - raw L n y - (x-y) =
      raw L n x-x-(raw L n y-y) by abel]
  apply lt_of_le_of_lt hh
  have hb : δ ≤ ε/(‖x-y‖+1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hb
  linarith

end LeanLibrary.TransitTranslation
