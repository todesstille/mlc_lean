module

public import LeanLibrary.ComplexDynamics.ExitPhase.Cover

/-! ExitPhase — Side. -/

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

theorem upper_side {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2))
    (hl : ParameterLands (direction x) c) (hc : 0 < c.im) {r : ℝ} (hr : 0 < r) :
    0 < (parameterRay (direction x) r).im := by
  have hn := direction_norm x
  have hi : (direction x).im < 0 := by
    have he : direction x = Complex.exp (↑(-x*(2*Real.pi)) * I) := by
      unfold direction
      push_cast
      ring_nf
    rw [he,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hx.1) (by positivity))
      (by nlinarith [mul_lt_mul_of_pos_right hx.2 Real.pi_pos])
  obtain ⟨s,h,hs⟩ := (
    ((Complex.continuous_im.continuousAt.tendsto.comp hl).eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
  by_contra! h'
  have ht : ContinuousOn (fun t => (parameterRay (direction x) t).im) (Ioi 0) :=
    Complex.continuous_im.comp_continuousOn (parameter_ray_continuous hn)
  obtain ⟨v,hv,he⟩ := isPreconnected_Ioi.intermediate_value
    (mem_Ioi.mpr hr) hs ht (show (0:ℝ) ∈ Icc _ _ from ⟨h',le_of_lt h⟩)
  obtain ⟨hm,he'⟩ := parameter_ray_coord hn (mem_Ioi.mp hv)
  have he'' := RealCoordinate.real_coord hm he
  rw [he',radiusPoint,im_mul_ofReal] at he''
  exact (mul_neg_of_neg_of_pos hi (Real.exp_pos _)).ne he''

theorem upper_edges : ∀ᶠ q : ℕ in atTop,
    ∀ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∀ r : ℝ, 0 < r →
      0 < (parameterRay (direction x) r).im := by
  filter_upwards [eventually_ge_atTop 3,
    SignedTip.uniform_height 0 (show (0:ℝ) < Real.pi^3 by positivity)] with q hq hu
  have ht := (abs_lt.mp (hu 0 (by simp))).1
  simp only [zero_im,zero_add] at ht
  have hc : 0 < (plane q 0).im := by
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ (q:ℝ)^3 by positivity)
    linarith [show 0 < Real.pi^3 by positivity]
  have hw := TruncatedWake.primary (show 1 < q by omega)
  have hb : (8:ℝ) ≤ 2^q := by
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq)
  have ha : 0 < firstAngle q ∧ firstAngle q < 1/4 := by
    unfold firstAngle
    exact ⟨by apply div_pos <;> linarith, by rw [div_lt_iff₀ (by linarith)];linarith⟩
  intro x hx r hr
  rcases (show x = firstAngle q ∨ x = 2*firstAngle q by simpa using hx) with rfl|rfl
  · exact upper_side ⟨ha.1,by linarith [ha.2]⟩ hw.left hc hr
  exact upper_side ⟨by linarith [ha.1],by linarith [ha.2]⟩ hw.right hc hr

end LeanLibrary.ExitPhase
