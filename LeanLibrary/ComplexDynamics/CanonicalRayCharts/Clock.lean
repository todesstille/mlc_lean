module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Result

/-! Determination of the entire lifted ray independently of a limit sequence. -/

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

/-- The entire backward itinerary of the trace determines the Fatou time. -/
theorem flight_unique (h : ∀ n : ℕ, trace (x-n) = trace (y-n)) : x = y := by
  have hh := TransitTranslation.difference (Ultrafilter.of_le atTop) x y
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hh
  refine tendsto_const_nhds.congr fun n => ?_
  rw [← HornNormalization.earlier,← HornNormalization.earlier,
    HornNormalization.position_formula,HornNormalization.position_formula,h,sub_self]

theorem primary_value (H : Primary d u t F) (hw : w ∈ half) :
    lavaurs t (F w) = output 1 0 w := by
  have hr : ready t 1 (F w) := by
    obtain ⟨_,hl⟩ := H.sheet.label
    exact (hl.carries hw).1
  exact (uniformize (e := 1) H Nat.one_pos hw hr (by simp [outAngle,squareIter])).2 hw

theorem halved (hw : w ∈ half) : w/2 ∈ half := by
  rw [show w / 2 = ((2:ℂ)^(-1:ℤ))*w by simp [div_eq_mul_inv,mul_comm]]
  exact scale_half hw _

theorem backward_value (H : Primary d u t F) (hw : w ∈ half) (n : ℕ) :
    trace (t + coord (F w) - n) = output 1 0 (w / 2^n) := by
  induction n generalizing w with
  | zero => simpa [lavaurs] using primary_value H hw
  | succ n ih =>
    have hh := abel (H.sheet.inside (halved hw))
    rw [H.doubles (halved hw),mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] at hh
    rw [hh,Nat.cast_succ,show t+(coord (F (w/2))+1)-(↑n+1) =
      t+coord (F (w/2))-↑n by ring,ih (halved hw),div_div,pow_succ']

theorem primary_coordinate (H : Primary d u t F) (H' : Primary d' u' t G) (hw : w ∈ half) :
    coord (F w) = coord (G w) := by
  apply add_left_cancel (a := t)
  exact flight_unique (fun n => (backward_value H hw n).trans (backward_value H' hw n).symm)

end LeanLibrary.CanonicalRayCharts
