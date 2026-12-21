module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Primary

/-! CanonicalRayCharts — Postcritical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRayCharts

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

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

theorem late_unramified (t : ℂ) : ∀ᶠ n : ℕ in atTop, deriv trace (t-n) ≠ 0 := by
  filter_upwards [late_shift t,TransitTranslation.flat (Ultrafilter.of_le atTop)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*‖t‖))]
      with n hn hf hm
  have hh := ((first_entire (t-n) (mem_univ _)).differentiableAt.hasDerivAt.comp
    t ((hasDerivAt_id' t).sub_const (n:ℂ))).sub_const (1/2)
  have he : trace (t-n) - 1/2 ≠ 0 := by
    intro he
    have hc := (hf t (mem_closedBall_zero_iff.mpr (by linarith))).2
    rw [← HornNormalization.earlier,HornNormalization.position_formula,he,inv_zero,
      neg_zero,zero_sub,norm_neg] at hc
    have hb := norm_sub_norm_le (n:ℂ) t
    rw [norm_natCast,norm_sub_rev] at hb
    linarith
  have ha := (hh.fun_inv he).neg
  have hd := ha.congr_of_eventuallyEq (f₁ := raw ω n) (Eventually.of_forall fun z =>
    (HornNormalization.earlier z n).symm)
  intro h
  apply hn
  rw [hd.deriv,h]
  simp

/-- All critical values of the entire outgoing map are postcritical, including
the case where the tested image could a priori be on the Julia set. -/
theorem critical_trace (hd : deriv trace t = 0) : ∃ n : ℕ, 0 < n ∧ trace t = Q^[n] 0 := by
  by_contra! h
  have hh (n : ℕ) : deriv trace (t-n) = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hn : trace (t-↑(n+1 : ℕ)) ≠ 0 := by
        intro he
        apply h _ (Nat.succ_pos n)
        rw [← he,TransitEnds.iterate,sub_add_cancel]
      have he := trace_step_d (t-↑(n+1 : ℕ))
      rw [show t-↑(n+1 : ℕ)+1 = t-n by push_cast; ring,ih] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero two_ne_zero hn)
  obtain ⟨n,hg⟩ := (late_unramified t).exists
  exact hg (hh n)

end LeanLibrary.CanonicalRayCharts
