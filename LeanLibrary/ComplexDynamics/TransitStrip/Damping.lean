module

public import LeanLibrary.ComplexDynamics.TransitStrip.Axis

/-! TransitStrip — Damping. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitStrip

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

theorem attenuation {D m : ℝ} (hm : 0 ≤ m) (hD : (m+3)^2 ≤ D) :
    0 ≤ 1 - 1/D ∧
    1/2 + 1/(m+3) ≤ (1/2 + 1/(m+2)) * (1 - 1/D) := by
  have hd : 1 ≤ D := by nlinarith
  have hd' : 0 < D := by linarith
  have he : 1/2 + 1/(m+2) ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (by linarith : 2 ≤ m+2)
    linarith
  have h₁ : 1 / D ≤ 1 / ((m+2)*(m+3)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h₂ : (1/2 + 1/(m+2)) * (1/D) ≤ 1 / ((m+2)*(m+3)) :=
    (mul_le_of_le_one_left (by positivity) he).trans h₁
  refine ⟨sub_nonneg.mpr (div_le_self (by norm_num) hd),?_⟩
  rw [mul_sub,mul_one]
  have hid : 1 / ((m+2)*(m+3)) = 1/(m+2) - 1/(m+3) := by field_simp; ring
  linarith

theorem imaginary_lower (h : 4 ≤ (recPos w 0).re) (n : ℕ) :
    (1/2 + 1/((n:ℝ)+2)) * |(recPos w 0).im| ≤ |(recPos w n).im| := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,one_mul]
  | succ n ih =>
    have hr := march (by linarith : 1 < (recPos w 0).re) n
    rw [add_zero] at hr
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hd : ((n:ℝ)+3)^2 ≤ normSq (recPos w n - 1) := by
      rw [normSq_apply,sub_re,one_re]
      nlinarith [sq_nonneg (recPos w n - 1).im]
    obtain ⟨hp,he⟩ := attenuation hn hd
    have hi : (recPos w (n+1)).im = (1-1/normSq (recPos w n - 1)) * (recPos w n).im := by
      rw [(IncomingBasin.step (by linarith : 1 < (recPos w n).re)).1,add_im,add_im,
        inv_im,sub_im,one_im]
      ring
    rw [Nat.cast_succ,show (n:ℝ)+1+2 = (n:ℝ)+3 by ring,hi,abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by
      rw [mul_comm (1/2 + 1/((n:ℝ)+2)),mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hp)

theorem imaginary_bound (h : 4 ≤ (recPos w 0).re) :
    |(recPos w 0).im| ≤ 2 * |(coord w).im| := by
  have hb : w ∈ basin := ⟨0,by linarith⟩
  have he : (1/2) * |(recPos w 0).im| ≤ |(coord w).im| := by
    apply ge_of_tendsto (coord_im hb).abs
    exact Eventually.of_forall fun i => le_trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
      (imaginary_lower h i)
  linarith

end LeanLibrary.TransitStrip
