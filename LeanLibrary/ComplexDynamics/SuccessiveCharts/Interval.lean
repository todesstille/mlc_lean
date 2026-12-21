module

public import LeanLibrary.ComplexDynamics.CuspAccess.Result

/-! The transition interval for consecutive imploded charts (Kapiamba v1, Proposition 3.6). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SuccessiveCharts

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

theorem scale (n k : ℕ) : factor n (k+1) = factor n k * factor n 1 := by
  simp [factor,Nat.mul_add,pow_add]

def radialTime (n : ℕ) (s : J) : ℝ := (1-s.val) * (1/factor n 1) + s.val

def join (d : ℕ → ℕ) (u θ : ℕ → ℂ) (k n : ℕ) (s : J) :=
  frame d u θ k n (radialTime (d n) s)

theorem bounds (n : ℕ) (s : J) : 1/factor n 1 ≤ radialTime n s ∧ radialTime n s ≤ 1 := by
  have hh : 1/factor n 1 ≤ 1 := div_le_self (by norm_num) (one_factor _ _)
  unfold radialTime
  constructor <;> nlinarith [s.property.1,s.property.2]

theorem time_mem (n : ℕ) (s : J) : (radialTime n s:ℂ) ∈ half := by
  show 0 < (radialTime n s:ℂ).re
  rw [ofReal_re]
  exact (div_pos zero_lt_one (pos_factor _ _)).trans_le (bounds n s).1

theorem ends (d : ℕ → ℕ) (u θ : ℕ → ℂ) (k n : ℕ) :
    join d u θ k n 0 = frame d u θ (k+1) n 1 ∧ join d u θ k n 1 = frame d u θ k n 1 := by
  unfold join frame
  rw [scale]
  simp [radialTime,chart,input,div_eq_mul_inv,mul_comm]

theorem continuous_join (he : ‖θ n‖ = 1) :
    Continuous (join d u θ k n) :=
  (regular he (pos_factor _ _) _).continuousOn.comp_continuous
    (show Continuous (fun s => (radialTime (d n) s:ℂ)) by unfold radialTime; fun_prop)
    (time_mem _)

theorem along_join (he : ‖θ n‖ = 1) :
    along (plane (d n) (u n)) (join d u θ k n) :=
  on_ray _ he (pos_factor _ _) (time_mem _) (fun _ => ofReal_im _)

theorem marked_join (he : ∀ i, ‖θ i‖ = 1) : marked (join d u θ k) d u θ := by
  refine Eventually.of_forall fun i s _ => ?_
  unfold join frame
  rw [energy (he i) (pos_factor _ _) (time_mem _ _),radial _ _ _ (pos_factor _ _)]
  simp [twist]

theorem scaled_join (he : ‖θ n‖ = 1) (s : J) :
    height (d n) (u n) k (join d u θ k n s) =
      height (d n) (u n) k 0 + radialTime (d n) s := by
  simp only [join,frame,TransitWindow.height,energy he (pos_factor _ _) (time_mem _ _),
    ofReal_re,mul_add,mul_div_cancel₀ _ (pos_factor _ _).ne']

theorem height_succ (n k : ℕ) (u z : ℂ) :
    height n u (k+1) z = height n u k z * factor n 1 := by
  rw [TransitWindow.height,TransitWindow.height,scale]
  ring

end LeanLibrary.SuccessiveCharts
