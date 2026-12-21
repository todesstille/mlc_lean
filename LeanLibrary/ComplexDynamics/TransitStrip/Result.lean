module

public import LeanLibrary.ComplexDynamics.TransitStrip.Crossing

/-! TransitStrip — Result. -/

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

theorem scale_half (hw : w ∈ half) (j : ℤ) : (2:ℂ)^j * w ∈ half := by
  show 0 < ((2:ℂ)^j * w).re
  rw [← ofReal_ofNat (n := 2),← ofReal_zpow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_pos (by positivity) hw

/-- An orbit in the open primary sheet must leave a fixed neighborhood
of the cusp in at least one of the two directions of time. -/
theorem departure (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ half) :
    ∃ j : ℤ, 1/24 ≤ dist (F (2^j * w)) (1/2) := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (recPos (F w) 0).re
  let z := (2:ℂ)^(-(n:ℤ)) * w
  have hz : z ∈ half := scale_half hw _
  have hp := forward_threshold H ht hz (fun m => by
    simpa [z,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),mul_assoc] using h ((m:ℤ)+(-(n:ℤ))))
  have he (m : ℕ) : 2^m*z ∈ half ∧ Q^[m] (F z) = F (2^m*z) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ',mul_assoc,iterate_succ_apply',ih.2]
      exact ⟨double_half ih.1,H.doubles ih.1⟩
  have hv : Q^[n] (F z) = F w := by
    rw [(he n).2]
    simp [z,zpow_neg]
  have hx := march (by linarith : 1 < (recPos (F z) 0).re) n
  have h₀ : recPos (F z) (n+0) = recPos (F w) 0 := by
    simp only [recPos,centered,add_zero,hv,iterate_zero_apply]
  rw [h₀] at hx
  linarith

end LeanLibrary.TransitStrip
