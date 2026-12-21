module

public import LeanLibrary.ComplexDynamics.TransitStrip.Result

/-! Nonzero boundary arguments on the primary sheet belong to the incoming basin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspAccess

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

theorem scale_edge (hw : w ∈ edge) (j : ℤ) : (2:ℂ)^j * w ∈ edge := by
  show 0 ≤ ((2:ℂ)^j * w).re
  rw [← ofReal_ofNat (n := 2),← ofReal_zpow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) hw

theorem right_edge (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ edge) :
    0 ≤ (E F w).re := by
  have hh := (continuous_re.continuousAt.tendsto.comp (H.ends.1.finite w hw)).comp
    (approach_half hw)
  exact ge_of_tendsto hh ((tendsto_nhdsWithin_iff.mp (approach_half hw)).2.mono
    fun _ hz => (TransitStrip.right H ht hz).le)

theorem pullback (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ edge)
    (hh : E F (2*w) = 1/2) : E F w = 1/2 := by
  rw [← H.doubles_edge H.ends.1 hw,quadraticMap] at hh
  have he : (E F w)^2 = (1/2:ℂ)^2 := by linear_combination hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  have hp := right_edge H ht hw
  rw [h] at hp
  norm_num at hp

theorem fixed : Q (1/2) = 1/2 := by norm_num [quadraticMap]

theorem fixed_orbit (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ edge)
    (hh : E F w = 1/2) (j : ℤ) : E F (2^j * w) = 1/2 := by
  induction j using Int.induction_on with
  | zero => simpa using hh
  | succ n ih =>
    rw [add_comm,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),zpow_one,mul_assoc,
      ← H.doubles_edge H.ends.1 (scale_edge hw _),ih,fixed]
  | pred n ih =>
    apply pullback H ht (scale_edge hw _)
    rw [← mul_assoc,show (2:ℂ) * 2^(-(n:ℤ)-1) = 2^(-(n:ℤ)) by
      simpa using (zpow_add₀ (by norm_num : (2:ℂ) ≠ 0) 1 (-(n:ℤ)-1)).symm]
    exact ih

end LeanLibrary.CuspAccess
