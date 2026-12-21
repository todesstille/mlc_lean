module

public import LeanLibrary.ComplexDynamics.IncomingCompactness.Estimate

/-! IncomingCompactness — Common. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingCompactness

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

theorem continuous_centered (n : ℕ) : Continuous (fun z => centered z n) := by
  have hc : Continuous Q := by unfold quadraticMap; fun_prop
  exact (hc.iterate n).sub continuous_const

theorem avoids (hw : w ∈ basin) (n : ℕ) : centered w n ≠ 0 := by
  have he := incoming_iff.mp ⟨_,repeated_shift (represents hw) n⟩
  intro hh
  rw [← interior_basin,show Q^[n] w = 1/2 from sub_eq_zero.mp hh] at he
  exact CuspInterior.not_inside he

theorem continuous_rec (hw : w ∈ basin) (n : ℕ) :
    ContinuousAt (fun z => recPos z n) w :=
  ((continuous_centered n).continuousAt.inv₀ (avoids hw n)).neg

theorem common_entry (hp : IsPreconnected S) (hx : x ∈ S) (hb : S ⊆ basin)
    (hu : ∀ w ∈ S, ‖coord w‖ ≤ a) :
    ∃ k : ℕ, 4 ≤ (recPos 0 k).re ∧ ∀ w ∈ S, 4 ≤ (recPos w k).re := by
  have ha := (norm_nonneg _).trans (hu x hx)
  obtain ⟨k,hk,hk'⟩ := (((converges (hb hx)).norm.eventually
    (gt_mem_nhds (show ‖coord x‖ < 2*a+1 by linarith [hu x hx]))).and
    ((goes_right (show (0:ℂ) ∈ basin from ⟨0,by norm_num [critical_base]⟩)).eventually
      (eventually_gt_atTop (2*a+5)))).exists
  have hc : ContinuousOn (fun z => ‖Δ z k‖) S :=
    fun z hz => ((continuous_rec (hb hz) k).sub_const (recPos 0 k)).norm.mono_left nhdsWithin_le_nhds
  have he (z : ℂ) (hh : ‖Δ z k‖ ≤ 2*a+1) : 4 ≤ (recPos z k).re := by
    have := (Complex.abs_re_le_norm (Δ z k)).trans hh
    rw [IncomingBasin.gap,sub_re,abs_le] at this
    linarith [this.1]
  refine ⟨k,by linarith,fun w hw => he w (le_of_not_gt fun h => ?_)⟩
  obtain ⟨z,hz,hz'⟩ := hp.intermediate_value hx hw hc
    (show 2*a+1 ∈ Icc ‖Δ x k‖ ‖Δ w k‖ from ⟨le_of_lt hk,h.le⟩)
  have hh := control (he z hz'.le) (by linarith)
  change ‖Δ z k‖ = 2*a+1 at hz'
  linarith [hu z hz]

end LeanLibrary.IncomingCompactness
