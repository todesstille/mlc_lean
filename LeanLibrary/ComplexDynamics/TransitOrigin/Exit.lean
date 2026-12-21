module

public import LeanLibrary.ComplexDynamics.TransitOrigin.Phase

/-! TransitOrigin — Exit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitOrigin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

theorem shifted_angle (hm : m ≤ n) :
    angle (n-m) (realPhase n - m) = realAngle n := by
  rw [realPhase,angle,Nat.cast_sub hm,show (n:ℂ)-m - (n - (realAngle n)⁻¹ - m)
    = (realAngle n)⁻¹ by abel,inv_inv]

theorem orbit_real (n j : ℕ) :
    (quadraticMap (param (realAngle n)))^[j] 0 = (flight n j:ℂ) + 1/2 := by
  have hc : param (realAngle n) = 1/4 + (speed n : ℂ)^2 := by
    rw [param,CardioidPortrait.cardioidParam,real_turn,realMultiplier]
    ring_nf
    simp [I_sq]
  induction j with
  | zero => norm_num [flight]
  | succ j ih =>
    rw [iterate_succ_apply',ih,show flight n (j+1) =
      RealPassage.advance (speed n) (flight n j) from iterate_succ_apply' _ _ _,
      RealPassage.advance,quadraticMap,hc]
    push_cast
    ring

def exitValue (L : Ultrafilter ℕ) (m : ℕ) : ℝ := 27/16 * (clock L m base).re

theorem exit_pos (hl : (L : Filter ℕ) ≤ atTop) (m : ℕ) :
    0 < exitValue L m := mul_pos (by norm_num) (positive hl on_real_line m)

theorem exit_limit (hl : (L : Filter ℕ) ≤ atTop) (m : ℕ) :
    Tendsto (fun n => flight n (n+1-m)) (L : Filter ℕ) (𝓝 (exitValue L m)) := by
  have hd := (tendsto_sub_atTop_nat m).mono_left hl
  have hc := (profile_uniform hd).tendsto_comp
    (profile_entire hd).continuous.continuousAt ((phase_limit.mono_left hl).sub_const (m:ℂ))
  have ha := turn_jet.2.2.continuousAt.tendsto.comp
    (real_angle_limit.mono_left hl)
  rw [turn_jet.2.1] at ha
  have hh := (ha.mul ((hc.const_mul (27/16)).const_add (1/2))).sub_const (1/2)
  rw [one_mul,add_sub_cancel_left] at hh
  have he : exitValue L m = (27/16 * clock L m base : ℂ).re := by
    rw [exitValue,show (27/16:ℂ) = ↑(27/16:ℝ) by push_cast;rfl,re_ofReal_mul]
  rw [he]
  refine (continuous_re.continuousAt.tendsto.comp hh).congr' ?_
  filter_upwards [(eventually_ge_atTop m).filter_mono hl] with n hn
  change (turn (realAngle n) * target (picture (n-m) (realPhase n - m)) - 1/2).re = _
  have hx := orbit_picture (n-m) (realPhase n - m)
  rw [shifted_angle hn,orbit_real,show n-m+1 = n+1-m by omega] at hx
  rw [← hx,add_sub_cancel_right,ofReal_re]

end LeanLibrary.TransitOrigin
