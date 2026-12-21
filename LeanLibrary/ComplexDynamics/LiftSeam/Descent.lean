module

public import LeanLibrary.ComplexDynamics.LiftSeam.Spacing

/-! Pass from uniform lift bounds to an analytic fundamental strip and descend it to the plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {F W : ℂ → ℂ}

def error (F : ℂ → ℂ) (w : ℂ) := F w - (w+1)

def uniformError (F : ℂ → ℂ) (a : ℂ) (D ε : ℝ) : Prop :=
  AnalyticOnNhd ℂ F (theta a D) ∧ ∀ w ∈ theta a D, ‖error F w‖ ≤ ε/32

def solution (F : ℂ → ℂ) (R : ℝ) := inverseAbel (error F) R

theorem Spaced.small (hs : Spaced a D R) (hu : uniformError F a D ε)
    (he : 0 ≤ ε) (hc : cost*ε ≤ ρ) (hr : ρ ≤ 1/32) :
    Small (error F) R ε ρ := by
  refine ⟨he,by linarith,hc,?_⟩
  intro z hz w hw
  have hb := hs.buffer (seam_strip hz).1 hw hr
  have hp : 0 < weight z/32 := div_pos (weight_pos z) (by norm_num)
  have hn := hb (mem_closedBall_self hp.le)
  have ha : AnalyticOnNhd ℂ (error F) (theta a D) :=
    fun _ hx => (hu.1 _ hx).sub (analyticAt_id.add analyticAt_const)
  refine ⟨ha _ hn,(hu.2 w hn).trans (by linarith),?_⟩
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hp
    (ha.differentiableOn.mono (closure_ball_subset_closedBall.trans hb)).diffContOnCl
    (fun v hv => hu.2 v (hb (sphere_subset_closedBall hv)))
  rwa [div_div_div_cancel_right₀ (by norm_num : (32:ℝ) ≠ 0)] at hd

theorem Spaced.fundamental (hs : Spaced a D R) (hu : uniformError F a D ε)
    (he : 0 ≤ ε) (hc : cost*ε ≤ ρ) (hr : ρ ≤ 1/32) :
    Fundamental F (solution F R) R ρ := by
  apply fundamental_strip (hs.small hu he hc hr)
  intro w
  unfold error
  ring

theorem Spaced.lands (hs : Spaced a D R) (hf : Fundamental F W R ρ) (hr : ρ ≤ 1/32) :
    MapsTo W strip (theta a D) := by
  intro z hz
  exact hs.buffer hz (hf.displacement z hz) hr
    (mem_closedBall_self (div_nonneg (weight_pos _).le (by norm_num)))

theorem Spaced.no_deck (hs : Spaced a D R) (hf : Fundamental F W R ρ) (hr : ρ ≤ 1/32)
    (hz : z ∈ strip) (hw : w ∈ strip) {n : ℤ} (he : W z = W w + n/a) : n = 0 := by
  by_contra hn
  have hd : W z - W w = (n:ℂ)/a := by rw [he,add_sub_cancel_left]
  have hl := hf.lower hz hw
  rw [hd] at hl
  have hu := hf.chord z hz w hw
  rw [hd] at hu
  have hv := abs_re_le_norm ((n:ℂ)/a - (z-w))
  rw [sub_re,sub_re] at hv
  have ht := abs_sub_abs_le_abs_sub ((n:ℂ)/a).re (z.re-w.re)
  have h₁ : ‖(n:ℂ)/a‖ ≤ 2*|((n:ℂ)/a).re| := by
    linarith [hs.angle.pole_slope n,norm_le_abs_re_add_abs_im ((n:ℂ)/a)]
  linarith [hs.size,hs.offset,hs.gap,pole_large a hn,re_strip hz,re_strip hw,
    abs_sub z.re w.re,mul_le_mul_of_nonneg_right hr (norm_nonneg (z-w))]

theorem Spaced.descend (hs : Spaced a D R) (hf : Fundamental F W R ρ) (hr : ρ ≤ 1/32)
    (hn : s ≠ 0) : AnalyticOnNhd ℂ (tau a s ∘ W) strip ∧ InjOn (tau a s ∘ W) strip ∧
      MapsTo (tau a s ∘ W) strip (punctures s) := by
  have ht (x : ℂ) (hx : x ∈ strip) : W x ∈ regularSet a := by
    refine pole_avoided hs.angle.1 (by norm_num : (0:ℝ) < 1) (fun n => ?_)
    have hd := hf.displacement _ hx
    have hu := dist_triangle ((R:ℂ)+x) (W x) ((n:ℂ)/a)
    rw [dist_comm _ (W x),dist_eq_norm (W x) ((n:ℂ)/a)] at hu
    linarith [hs.clearance hx n,hs.size,mem_closedBall.mp hd,
      mul_le_mul_of_nonneg_right hr (weight_pos x).le,weight_pos x]
  refine ⟨fun x hx => (tau_analytic a s _ (ht x hx)).comp (hf.analytic x hx),?_,
    fun _ hx => tau_maps hn (ht _ hx)⟩
  intro z hz w hw he
  obtain ⟨n,hv⟩ := (deck hs.angle.1 hn (ht _ hz) (ht _ hw)).mp he
  rw [hs.no_deck hf hr hz hw hv] at hv
  exact hf.injective hz hw (by simpa using hv)

def plane (h : ℂ → ℂ) (a : ℂ) (R : ℝ) :=
  tau a (fixedPt h a) ∘ solution (liftMap h a) R

open LeanLibrary.TwistedDomains

theorem Spaced.equation (hs : Spaced a D R) (hl : IsLift h a (theta a D))
    (hf : Fundamental (liftMap h a) (solution (liftMap h a) R) R ρ) (hr : ρ ≤ 1/32)
    (hz : z ∈ seam) : plane h a R (z+1) = twist h (turn a) (plane h a R z) := by
  simp only [plane,comp_apply,hf.conjugates z hz]
  exact hl.equation _ (hs.lands hf hr (seam_strip hz).1)

end LeanLibrary.LiftSeam
