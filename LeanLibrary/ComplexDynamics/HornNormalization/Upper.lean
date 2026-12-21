module

public import LeanLibrary.ComplexDynamics.HornNormalization.Step
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Upper. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornNormalization

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

theorem telescope (hR : 4 ≤ R) (ht : 0 < t.im)
    (hB : ∀ w : ℂ, w.im = t.im → R ≤ ‖position w‖)
    (hi : 0 < (position t).im) (n : ℕ) :
    0 < (position (t+n)).im ∧
    ‖timer (position (t+n)) - timer (position t) - n‖ ≤
      48 * (budget R (position (t+n)).re - budget R (position t).re) := by
  induction n with
  | zero => simp [hi]
  | succ n ih =>
    let x := position (t+n)
    have h : R ≤ ‖x‖ := hB _ (by simp)
    rw [Nat.cast_succ,← add_assoc,advances (by simpa using ht : 0 < (t+n).im)]
    refine ⟨stays_above (hR.trans h) ih.1,?_⟩
    rw [show timer (forward x) - timer (position t) - ((n:ℂ)+1) =
      (timer (forward x) - timer x - 1) + (timer x - timer (position t) - n) by ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((step_error (hR.trans h) ih.1).trans (charge hR h)) ih.2).trans ?_)
    dsimp [x]
    exact le_of_eq (by ring)

theorem upper_bound (hR : 4 ≤ R) (ht : 0 < t.im)
    (hB : ∀ w : ℂ, w.im = t.im → R ≤ ‖position w‖) :
    ‖horn t - t‖ ≤ 96/R := by
  apply le_of_tendsto (measure (domain (Or.inl ht))).norm
  have hr : 0 < R := by linarith
  filter_upwards [positive_start ht] with m hm
  have hh : (t-m).im = t.im := by simp
  have hb := (telescope hR (hh.symm ▸ ht : 0 < (t-m).im)
    (fun z hz => hB z (hz.trans hh)) hm (2*m)).2
  rw [show t - m + ↑(2*m : ℕ) = t + m by push_cast; ring] at hb
  refine hb.trans ?_
  have h₁ := (abs_le.mp (allowance hr (position (t+m)).re)).2
  have h₂ := (abs_le.mp (allowance hr (position (t-m)).re)).1
  rw [show 96/R = 96 * (1/R) by ring]
  linarith

theorem upper_end :
    Tendsto (fun z : ℂ => horn z - z) (comap Complex.im atTop) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := 4 + 96/ε
  have hM : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have h : 0 < M := by linarith
  obtain ⟨B,hb,hs⟩ := position_large h
  filter_upwards [(tendsto_comap.eventually (eventually_gt_atTop B))] with z hz
  rw [dist_zero_right]
  refine (upper_bound hM (hb.trans hz) (fun w hw => (hs w (hw.symm ▸ hz)).le)).trans_lt ?_
  rw [div_lt_iff₀ h]
  dsimp [M]
  field_simp
  linarith

end LeanLibrary.HornNormalization
