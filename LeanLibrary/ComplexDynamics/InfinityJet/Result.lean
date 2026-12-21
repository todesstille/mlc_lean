module

public import LeanLibrary.ComplexDynamics.InfinityJet.Displacement

/-! InfinityJet — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InfinityJet

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

theorem radius_pos : 0 < radius := by norm_num [radius]

theorem drift_bound (h : f ∈ baseClass) (hz : z ∈ ball (0:ℂ) radius) :
    ‖drift f z‖ ≤ errInf := by
  have hh (w : ℂ) (hw : w ∈ ball (0:ℂ) radius) (hn : w ≠ 0) : ‖drift f w‖ ≤ errInf := by
    have hg := (mem_ball_zero_iff.mp hw).le
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
    rw [← norm_mul,drift_eq h hg hn,mul_comm _ errInf]
    exact (infinity_error h hg hn).2
  by_cases hn : z = 0
  · subst z
    apply le_of_tendsto (((drift_regular h _ hz).continuousAt.norm).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) radius_pos),
      self_mem_nhdsWithin] with w hw hn using hh w hw hn
  exact hh _ hz hn

theorem term_bound (h : f ∈ baseClass) : ‖slopeTerm f‖ ≤ errInf := by
  rw [slopeTerm,norm_div,norm_neg]
  exact (div_le_self (norm_nonneg _) (coefficient_bounds h).1).trans
    (drift_bound h (mem_ball_self radius_pos))

def constant : ℝ := (errInf+errInf)/radius

theorem constant_pos : 0 < constant := by norm_num [constant,errInf,radius]

theorem expansion (h : f ∈ baseClass) (hz : ‖z‖ < radius) (hn : z ≠ 0) :
    f z ≠ 0 ∧ ‖transit f (f z) - transit f z - 1 - drift f 0*z‖ ≤ constant * ‖z‖^2 := by
  have hm : MapsTo (drift f) (ball 0 radius) (closedBall (drift f 0) (errInf+errInf)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact norm_sub_le_of_le (drift_bound h hw) (drift_bound h (mem_ball_self radius_pos))
  have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball (drift_regular h).differentiableOn hm
    (mem_ball_zero_iff.mpr hz)
  rw [dist_zero_right,dist_eq_norm] at hd
  refine ⟨(infinity_error h hz.le hn).1,?_⟩
  rw [← drift_eq h hz.le hn,mul_comm z,← sub_mul,norm_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

end LeanLibrary.InfinityJet
