module

public import LeanLibrary.ComplexDynamics.FirstAccess.Crossing

/-! FirstAccess — Root. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstAccess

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

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

open LeanLibrary.ShrinkingAccess LeanLibrary.HornContinuation LeanLibrary.HornCovering

variable {U : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.SeamLanding

open LeanLibrary.PhysicalSeams

open LeanLibrary.CardioidPortrait LeanLibrary.FullPrimaryPortrait

theorem root_parameter (n : ℕ) :
    plane n (-1) = cardioidParam (primaryMultiplier (n+1)) := by
  simp only [plane,CriticalShot.angle,sub_neg_eq_add,LiftedFamily.param,primaryMultiplier,
    LiftedPortrait.internalRotation,one_div,ofReal_inv,ofReal_natCast,turn,kappa,
    Nat.cast_add,Nat.cast_one,ofReal_add,ofReal_one]
  congr 2
  exact mul_comm _ _

theorem end_limit :
    Tendsto (fun n : ℕ => primaryMultiplier (n+1)/2) atTop (𝓝 (1/2)) := by
  have hc : Continuous (fun t : ℝ => LiftedPortrait.internalRotation t / 2) := by
    unfold LiftedPortrait.internalRotation
    fun_prop
  have hl := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he : LiftedPortrait.internalRotation 0 = 1 := by simp [LiftedPortrait.internalRotation]
  simpa only [primaryMultiplier,comp_def,Nat.cast_add,Nat.cast_one,he] using hl

theorem first_period (n : ℕ) : periodicDirection (n+1) (label id 1 n) := period _ _

theorem primary_ray (hn : 0 < n) :
    potential (plane n (-1)) 0 = 0 ∧
    Tendsto (upperRay (plane n (-1)) (label id 1 n)) (𝓝[>] 0) (𝓝 (primaryMultiplier (n+1)/2)) := by
  have he : label id 1 n = firstDirection (n+1) := by simp [label,firstDirection]
  have hp : 1 < n+1 := by omega
  have hm := (primitive_witness (Nat.succ_pos n) (primitive_primary hp)).1
  have hu := (first_period n).1
  rw [root_parameter]
  refine ⟨potential_zero.mpr (Complex.mem_mandelbrotSet_iff.mp hm),?_⟩
  have hl := (first_lands hp).2
  rw [← he] at hl
  apply Filter.Tendsto.congr' _ hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (upper_connected hm hu ht).symm

end LeanLibrary.FirstAccess
