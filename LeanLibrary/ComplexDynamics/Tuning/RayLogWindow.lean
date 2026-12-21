module

public import LeanLibrary.ComplexDynamics.Tuning.RootAsymptotic

/-! Uniform control of logarithmic displacement on external ray segments. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}


/-- Logarithm of displacement from a filled point along an external ray. -/
def rayLog (B : ℂ → ℂ) (u : ℂ) (t : ℝ) :=
  B (radiusPoint u t) + (t : ℂ) - Complex.log u

def logProbe (B : ℂ → ℂ) (u : ℂ) (D t : ℝ) (w : ℂ) :=
  B (probeArg u D t w) + (t:ℂ) * probeMap D w - Complex.log u

theorem exp_rayLog (hb : diskLog g x B) (hu : ‖u‖ = 1) (ht : 0 < t) :
    Complex.exp (rayLog B u t) = dynRay g u t - x := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rw [rayLog,Complex.exp_sub,Complex.exp_log hn,Complex.exp_add,hb.2 _ (ray_arg hu ht).1,
    ← dynRay, radiusPoint,ofReal_exp,ofReal_neg,Complex.exp_neg]
  field_simp

theorem re_rayLog (hb : diskLog g x B) (hu : ‖u‖ = 1) (ht : 0 < t) :
    (rayLog B u t).re = Real.log ‖dynRay g u t - x‖ := by
  rw [← exp_rayLog hb hu ht,norm_exp,Real.log_exp]

theorem exp_logProbe (hb : diskLog g x B) (hu : ‖u‖ = 1) (hd : 2 ≤ D)
    (ht : 0 < t) (hw : w ∈ unitBall) :
    Complex.exp (logProbe B u D t w) = rayWindow g u D t w - x := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rw [logProbe,Complex.exp_sub,Complex.exp_log hn,Complex.exp_add,
    hb.2 _ (probe_depth hu hd ht hw).1,← rayWindow,probeArg,neg_mul,Complex.exp_neg]
  field_simp

theorem logProbe_values (B : ℂ → ℂ) (u : ℂ) (hd : 2 ≤ D) (t : ℝ) :
    logProbe B u D t 0 = rayLog B u t ∧
    logProbe B u D t (probePoint D) = rayLog B u (D*t) := by
  obtain ⟨h0,h1⟩ := probe_values hd (probe_ratio_pos hd)
  simp only [logProbe,rayLog,probeArg,radiusPoint,h0,h1,mul_one,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_mul,mul_comm (t:ℂ) (D:ℂ),neg_mul,and_self]

theorem logProbe_regular (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1) :
    AnalyticOnNhd ℂ (logProbe B u D t) unitBall ∧
    InjOn (Complex.exp ∘ logProbe B u D t) unitBall := by
  have hr := fun w (hw : w ∈ unitBall) => probe_depth hu hd ht hw
  have hi := arg_inj hu hd ht (fun _ hw => probe_strip hd ht hs hw)
  obtain ⟨ha,hj⟩ := window_regular h (fun _ hw => (hr _ hw).1) (arg_analytic u hd t) hi
  have hc : ContinuousOn (logProbe B u D t) unitBall :=
    ((hb.1.comp (arg_analytic u hd t).continuousOn
      (fun z hz => (hr z hz).1.1)).add (continuousOn_const.mul
        (probe_regular hd).1.continuousOn)).sub continuousOn_const
  have he : EqOn (Complex.exp ∘ logProbe B u D t) (fun w => rayWindow g u D t w - x)
      unitBall := fun _ hw => exp_logProbe hb hu hd ht hw
  refine ⟨LeanLibrary.Surgery.log_analytic isOpen_ball hc
    ((ha.differentiableOn.sub_const x).congr (fun _ hz => he hz)),?_⟩
  intro z hz w hw hzw
  exact hj hz hw (sub_left_inj.mp ((he hz).symm.trans (hzw.trans (he hw))))

/-- A large step of the logarithm forces the probe to cover a disk in the
logarithmic plane. The whole probe is injective even after exponentiation. -/
theorem rayLog_omission (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    (hy : z ∉ logProbe B u D t '' unitBall) :
    ‖rayLog B u (D*t) - rayLog B u t‖ ≤ probeCost D * ‖z-rayLog B u t‖ := by
  obtain ⟨ha,hi⟩ := logProbe_regular h hb hu hd ht hs
  have hh := disk_omission ha (fun _ hz _ hw he => hi hz hw (congrArg Complex.exp he))
    (probe_inside hd) hy
  rwa [(logProbe_values B u hd t).1,(logProbe_values B u hd t).2] at hh

def rayStepBound (D : ℝ) := probeCost D * ‖2*(Real.pi:ℂ)*I‖

theorem logProbe_omits (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1) :
    rayLog B u t + 2*(Real.pi:ℂ)*I ∉ logProbe B u D t '' unitBall := by
  let a := 2*(Real.pi:ℂ)*I
  have hn : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have he : rayLog B u t + a ∉ logProbe B u D t '' unitBall := by
    rintro ⟨w,hw,he⟩
    have hz : (0:ℂ) ∈ unitBall := mem_ball_self one_pos
    have hw' : w = 0 := (logProbe_regular h hb hu hd ht hs).2 hw hz (by
      rw [comp_apply,comp_apply,he,(logProbe_values B u hd t).1]
      exact Complex.exp_periodic _)
    rw [hw',(logProbe_values B u hd t).1] at he
    exact hn (add_left_cancel ((add_zero _).trans he)).symm
  exact he

theorem rayLog_step (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1) :
    ‖rayLog B u (D*t) - rayLog B u t‖ ≤ rayStepBound D := by
  have he := logProbe_omits h hb hu hd ht hs
  simpa only [add_sub_cancel_left,rayStepBound] using rayLog_omission h hb hu hd ht hs he

end LeanLibrary.Tuning
