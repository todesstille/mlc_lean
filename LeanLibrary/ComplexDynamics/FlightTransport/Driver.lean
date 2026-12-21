module

public import LeanLibrary.ComplexDynamics.FlightTransport.Nested

/-! FlightTransport — Driver. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightTransport

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

def sample (u : ℕ → ℂ) (n : ℕ) := plane n (u n)

theorem sample_limit (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (sample u) atTop (𝓝 (1/4)) := by
  rw [← at_cusp]
  have hc : Continuous param := by unfold param CardioidPortrait.cardioidParam turn;fun_prop
  exact hc.continuousAt.tendsto.comp (parameter_convergence tendsto_id hu)

theorem reference_eq (n : ℕ) : reference n = sample realPhase n := by
  have he : angle n (realPhase n) = realAngle n := by simp [angle,realPhase]
  rw [reference,sample,plane,he,param,CardioidPortrait.cardioidParam,real_turn,realMultiplier]
  ring_nf
  simp [I_sq]

theorem driven (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => driver n (sample u n)) atTop (𝓝 (slope₀*(t-base))) := by
  let R := ‖t‖+‖base‖+1
  have hh : ∀ᶠ n in atTop, ‖u n‖ < R ∧ ‖realPhase n‖ < R ∧ R < (n:ℝ) :=
    (hu.norm.eventually (gt_mem_nhds (by unfold R;linarith [norm_nonneg base]))).and
      ((phase_limit.norm.eventually (gt_mem_nhds (by unfold R;linarith [norm_nonneg t]))).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)))
  have ht : Tendsto (fun n => chord n (u n) (realPhase n)) atTop (𝓝 slope₀) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hh,uniform_chord R hε] with n hn hs
    rw [dist_eq_norm]
    exact hs _ _ hn.1.le hn.2.1.le
  refine (ht.mul (hu.sub phase_limit)).congr' ?_
  filter_upwards [hh] with n hn
  have ha (v : ℂ) (hv : ‖v‖ < R) : (n:ℂ)-v ≠ 0 :=
    sub_ne_zero.mpr fun he => by rw [← he,norm_natCast] at hv;exact hn.2.2.not_ge hv.le
  rw [driver,reference_eq]
  exact (MeridianArc.factor (ha _ hn.1) (ha _ hn.2.1)).symm

theorem offset (hu : Tendsto u atTop (𝓝 t)) (m : ℕ) :
    Tendsto (fun n => (quadraticMap (sample u n))^[n+1-m] 0) atTop
      (𝓝 (trace (t-m))) := by
  refine (orbit_convergence (tendsto_sub_atTop_nat m) (hu.sub_const (m:ℂ))).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have he : angle (n-m) (u n - m) = angle n (u n) := by
    rw [angle,Nat.cast_sub hn,sub_sub_sub_cancel_right];rfl
  change turn (angle (n-m) (u n-m)) * target (picture (n-m) (u n-m)) = _
  rw [← orbit_picture,he,show n-m+1 = n+1-m by omega]
  rfl

end LeanLibrary.FlightTransport
