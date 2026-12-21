module

public import LeanLibrary.ComplexDynamics.SmallAngularAccess.Axis

/-! SmallAngularAccess — Angle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SmallAngularAccess

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.CriticalSymmetry LeanLibrary.CuspChart

theorem flip_ray {a : ℝ} {e c : ℂ} (he : ‖e‖ = 1) (ha : potential c 0 < a) :
    upperRay c (-e) a = -upperRay c e a := by
  rw [upperRay,upperRay,show rayInput c (-e) a = -rayInput c e a by
    simp [rayInput,radiusPoint,neg_div],negative_high (basin_series c) (upper_input he ha)]

theorem shift (a θ : ℝ) (c : ℂ) {b : ℝ} (hb : 0 < b) :
    chart c 1 b (((b*(a-potential c 0):ℝ):ℂ) - CuspChart.offset (b*θ)) =
      upperRay c (direction θ) a := by
  rw [← real_point _ _ hb,chart,chart,input,input,one_mul,direction,← Complex.exp_add]
  unfold CuspChart.offset
  have hn := ofReal_ne_zero.mpr hb.ne'
  rw [ofReal_mul b θ]
  congr 2
  field_simp
  ring

theorem shift_size (a : ℝ) : ‖CuspChart.offset a‖ = |a| * (2*Real.pi) := by
  simp [CuspChart.offset,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem angular_bound {c : ℂ} {a θ : ℝ} (ha : 0 < a) (hh : a ≤ 1)
    (hg : potential c 0 < a/2) (hs : |θ| * (2*Real.pi) < a/2) :
    dist (upperRay c (direction θ) a) (upperRay c 1 a) ≤
      (16 * Real.exp 2 * (2*Real.pi)) * |θ/a| := by
  let z : ℂ := ((1*(a-potential c 0):ℝ):ℂ)
  have hz : z.re = a - potential c 0 := by simp [z]
  have hd {w : ℂ} (hw : w ∈ ball z (a/2)) :
      w ∈ half ∧ potential c 0 + w.re/1 ≤ 2 := by
    have h := abs_re_le_norm (w-z)
    rw [sub_re,hz,← dist_eq_norm] at h
    obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans_lt (mem_ball.mp hw))
    exact ⟨show 0 < w.re by linarith, by linarith⟩
  let f := chart c 1 1
  have hf {w : ℂ} (hw : w ∈ ball z (a/2)) : ‖f w‖ ≤ 4 * Real.exp 2 :=
    (growth (c := c) norm_one one_pos (hd hw).1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd hw).2) (by norm_num))
  have hm : MapsTo f (ball z (a/2)) (closedBall (f z) (4*Real.exp 2 + 4*Real.exp 2)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact norm_sub_le_of_le (hf hw) (hf (mem_ball_self (half_pos ha)))
  have he : dist (z - CuspChart.offset (1*θ)) z = |θ| * (2*Real.pi) := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,one_mul,shift_size]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((regular norm_one one_pos c).differentiableOn.mono (fun _ hw => (hd hw).1)) hm
      (mem_ball.mpr (he.trans_lt hs))
  rw [he] at h
  change dist (chart c 1 1 (z - CuspChart.offset (1*θ))) (chart c 1 1 z) ≤ _ at h
  unfold z at h
  rw [shift _ _ _ one_pos,real_point _ _ one_pos] at h
  rw [abs_div,abs_of_pos ha]
  exact h.trans_eq (by ring)

end LeanLibrary.SmallAngularAccess
