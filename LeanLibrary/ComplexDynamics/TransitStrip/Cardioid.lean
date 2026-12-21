module

public import LeanLibrary.ComplexDynamics.CuspChart.Result

/-! The strip condition on escaping marks and a bound on the reciprocal incoming coordinate. -/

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

theorem zero_on_cardioid (he : ∀ᶠ n in atTop, plane n z ∈ closure mainCardioid) :
    green z = 0 := by
  have hh : closure mainCardioid ⊆ mandelbrotSet :=
    closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
  apply tendsto_nhds_unique (moving_green tendsto_id (tendsto_const_nhds (x := z)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with n hn
  simp [scaled,(height_membership _).mpr (hh hn)]

theorem upper_zero (hz : 0 ≤ z.im) : green z = 0 :=
  zero_on_cardioid (Eventually.of_forall fun _ => BottomCut.upper_cardioid hz)

theorem conjugate (hc : conj c ∈ closure mainCardioid) : c ∈ closure mainCardioid := by
  rw [← Tuning.closed_cardioid_image] at hc ⊢
  obtain ⟨v,hv,he⟩ := hc
  refine ⟨conj v,mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_conj]; exact mem_closedBall_zero_iff.mp hv
  · simpa [CardioidPortrait.cardioidParam,map_ofNat] using congrArg (conj : ℂ → ℂ) he

theorem lower_zero (hz : z.im < -2*Real.pi) : green z = 0 := by
  have hm : 0 < (mirror z).im := by
    simp [mirror,LogarithmicRotation.kappa]
    linarith
  have hp := (continuous_im.continuousAt.tendsto.comp (move_limit z)).eventually (lt_mem_nhds hm)
  apply zero_on_cardioid
  filter_upwards [hp,move_identity z] with n h hn
  apply conjugate
  change plane n (move n z) = conj (plane n z) at hn
  rw [← hn]
  exact BottomCut.upper_cardioid (le_of_lt h)

theorem strip (hz : 0 < green z) : -2*Real.pi ≤ z.im ∧ z.im < 0 :=
  ⟨le_of_not_gt fun h => hz.ne' (lower_zero h),lt_of_not_ge fun h => hz.ne' (upper_zero h)⟩

theorem coord_strip (ht : t.im = 0) (hw : w ∈ escaping t 1) :
    -2*Real.pi ≤ (coord w).im ∧ (coord w).im < 0 := by
  have hh : 0 < green (t + coord w) := by
    rw [green,at_cusp]
    exact hw.2
  simpa [ht] using strip hh

end LeanLibrary.TransitStrip
