module

public import LeanLibrary.ComplexDynamics.HornRamification.Incoming

/-! HornRamification — Outgoing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornRamification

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

open LeanLibrary.HornNormalization

open LeanLibrary.AbelSeam

open LeanLibrary.HornContinuation

theorem late_shift (t : ℂ) : ∀ᶠ n : ℕ in atTop, deriv (raw ω n) t ≠ 0 := by
  filter_upwards [TransitTranslation.derivative (Ultrafilter.of_le atTop)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*‖t‖))] with n hn hm
  have hh := (hn t (mem_closedBall_zero_iff.mpr (by linarith))).2
  intro he
  rw [he,zero_sub,norm_neg,norm_one] at hh
  norm_num at hh

theorem trace_step_d (t : ℂ) : deriv trace (t+1) = 2 * trace t * deriv trace t := by
  have hd (x : ℂ) := (LavaursFibers.first_entire x (mem_univ _)).differentiableAt.hasDerivAt
  have hs := (hd (t+1)).comp t ((hasDerivAt_id' t).add_const 1)
  rw [mul_one] at hs
  apply hs.unique
  apply ((hasDerivAt_quadraticMap (1/4) _).comp t (hd t)).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by simp [trace_step,at_cusp]

theorem past (ht : t ∈ region) (m : ℕ) : t-m ∈ region :=
  (HornContinuation.period (t-m) m).1.mp (by simpa)

theorem outgoing_tail (ht : t ∈ region) :
    ∀ᶠ n : ℕ in atTop, deriv trace (t-n) ≠ 0 := by
  filter_upwards [late_shift t] with n hn
  have hh := ((LavaursFibers.first_entire (t-n) (mem_univ _)).differentiableAt.hasDerivAt.comp
    t ((hasDerivAt_id' t).sub_const (n:ℂ))).sub_const (1/2)
  have he : trace (t-n) - 1/2 ≠ 0 :=
    IncomingCompactness.avoids (past ht n) 0
  have ha := (hh.fun_inv he).neg
  have hd := ha.congr_of_eventuallyEq (f₁ := raw ω n) (Eventually.of_forall fun z =>
    (earlier z n).symm)
  intro h
  apply hn
  rw [hd.deriv,h]
  simp

theorem critical_outgoing (ht : t ∈ region) :
    deriv trace t = 0 ↔ ∃ n : ℕ, 0 < n ∧ trace (t-n) = 0 := by
  constructor
  · intro hn
    by_contra! h
    have hh (n : ℕ) : deriv trace (t-n) = 0 := by
      induction n with
      | zero => simpa
      | succ n ih =>
        have he := trace_step_d (t-↑(n+1 : ℕ))
        rw [show t-↑(n+1 : ℕ)+1 = t-n by push_cast; ring,ih] at he
        exact (mul_eq_zero.mp he.symm).resolve_left
          (mul_ne_zero two_ne_zero (h _ (Nat.succ_pos n)))
    obtain ⟨n,hg⟩ := (outgoing_tail ht).exists
    exact hg (hh n)
  · rintro ⟨_ | n,hn,he⟩
    · exact (lt_irrefl _ hn).elim
    have hh : deriv trace (t-n) = 0 := by
      rw [show t-n = t-↑(n+1 : ℕ)+1 by push_cast; ring,trace_step_d,he,mul_zero,zero_mul]
    clear hn he
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      apply ih
      rw [show t-n = t-↑(n+1 : ℕ)+1 by push_cast; ring,trace_step_d,hh,mul_zero]

end LeanLibrary.HornRamification
