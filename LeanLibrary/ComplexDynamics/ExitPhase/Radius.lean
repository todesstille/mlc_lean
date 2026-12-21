module

public import LeanLibrary.ComplexDynamics.ExitPhase.Side

/-! ExitPhase — Radius. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitPhase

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

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

open LeanLibrary.JointTransit

open LeanLibrary.LavaursCapture LeanLibrary.ClosedWake LeanLibrary.UnitFractionOrbit
open LeanLibrary.PeriodicEdges LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.RayWindow LeanLibrary.LeftRay LeanLibrary.DyadicOrientation

variable {p : ℕ → ℕ}

theorem radius_limit (hp : Tendsto p atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => (p n:ℝ)^3 * dist (plane (p n) (u n)) (plane (p n) 0))
      atTop (𝓝 (2*Real.pi^2*‖t‖)) := by
  let A := ‖t‖+1
  have ha : 0 < A := by unfold A; positivity
  have hb := hu.norm.eventually (gt_mem_nhds (show ‖t‖ < A by unfold A; linarith))
  have hc : Tendsto (fun n => chord (p n) (u n) 0) atTop (𝓝 slope₀) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hb,hp.eventually (uniform_chord A hε)] with n hn hs
    rw [dist_eq_norm]
    exact hs _ _ hn.le (by simpa using ha.le)
  have he := (hc.mul hu).norm
  rw [norm_mul,SignedTip.real_slope,norm_real,Real.norm_of_nonneg (by positivity)] at he
  refine he.congr' ?_
  filter_upwards [hb,(tendsto_natCast_atTop_atTop.comp hp).eventually
    (eventually_gt_atTop A)] with n hn hi
  have hl : A < (p n:ℝ) := hi
  have hg (z : ℂ) (hz : ‖z‖ ≤ A) : (p n:ℂ)-z ≠ 0 :=
    sub_ne_zero.mpr fun hh => by rw [← hh,norm_natCast] at hz;exact hl.not_ge hz
  have hf := MeridianArc.factor (hg _ hn.le) (hg 0 (by simpa using ha.le))
  rw [sub_zero] at hf
  rw [← hf,norm_mul,norm_pow,norm_natCast,dist_eq_norm]

theorem strip (hp : Tendsto p atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (he : ∀ n, plane (p n) (u n) ∉ mandelbrotSet)
    (hi : ∀ n, 0 < (plane (p n) (u n)).im) :
    t.im ∈ Icc (-Real.pi) 0 := by
  have hh : Tendsto (fun n => (u n).im) atTop (𝓝 t.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hu
  refine ⟨?_,le_of_tendsto hh (Eventually.of_forall fun n => le_of_not_ge fun hn =>
    he n (closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
      (BottomCut.upper_cardioid hn)))⟩
  by_contra! h
  let b := (-Real.pi+t.im)/2
  have hb : t.im < b := by unfold b; linarith
  have hl : 0 < -(2 * Real.pi^2 * (b + Real.pi)) := by
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (by unfold b; linarith))
  obtain ⟨n,hs,hb',ha⟩ := ((hp.eventually (SignedTip.uniform_height (‖t‖+1) hl)).and
    ((hh.eventually (gt_mem_nhds hb)).and
      (hu.norm.eventually (gt_mem_nhds (show ‖t‖ < ‖t‖+1 by linarith))))).exists
  have hh' := (abs_lt.mp (hs _ ha.le)).2
  have hn := mul_nonneg (show (0:ℝ) ≤ (p n:ℝ)^3 by positivity) (hi n).le
  linarith [mul_lt_mul_of_pos_left hb' (show (0:ℝ) < 2 * Real.pi^2 by positivity)]

end LeanLibrary.ExitPhase
