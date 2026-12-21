module

public import LeanLibrary.ComplexDynamics.PrimaryRayTails.Result

/-! Intermediate iterates far from both ends of the first passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MiddleIterates

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

theorem reindex (hd : Tendsto d atTop atTop) :
    Tendsto (fun p : ℕ × ℕ => (p.1,d p.2)) nested nested := by
  intro V hV
  change ∀ᶠ p in nested, (p.1,d p.2) ∈ V
  exact eventually_curry_iff.mpr ((eventually_curry_iff.mp
    (show ∀ᶠ p in nested, p ∈ V from hV)).mono (fun i hi => hd.eventually hi))

theorem middle_zero (hd : Tendsto d atTop atTop)
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => d i + 1 - r i) atTop atTop) :
    Tendsto (fun i => flight (d i) (r i)) atTop (𝓝 0) := by
  refine ignore_outer (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (early_zero.comp (reindex hd)) (late_zero.comp (reindex hd)) ?_ ?_)
  · refine eventually_curry_iff.mpr (Eventually.of_forall fun j => ?_)
    exact (hr.eventually (eventually_ge_atTop j)).mono fun i hi => flight_mono _ hi
  refine eventually_curry_iff.mpr (Eventually.of_forall fun j => ?_)
  filter_upwards [hs.eventually (eventually_ge_atTop (j+1))] with i hi
  exact flight_mono _ (by dsimp at *;omega)

theorem mid_drift (hd : Tendsto d atTop atTop)
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => d i + 1 - r i) atTop atTop) :
    Tendsto (fun i => drift (d i) (r i)) atTop (𝓝 0) := by
  have ha := middle_zero hd hr hs
  have hb : Tendsto (fun i => d i + 1 - (r i+1)) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (j+1))] with i hi
    omega
  have he := (middle_zero hd ((tendsto_add_atTop_nat 1).comp hr) hb).sub ha
  rw [sub_zero] at he
  exact he.congr fun i => by simp [flight_step]

theorem entry_change (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hv : Tendsto v atTop (𝓝 w)) (hw : incoming w s) :
    Tendsto (fun j : ℕ × ℕ => change (d j.2) (plane (d j.2) (u j.2)) (v j.2) j.1)
      nested (𝓝 s) := by
  refine twice (f := fun m n => change (d n) (plane (d n) (u n)) (v n) m) (fun m => ?_) hw
  have hf := (entry_limit m).comp hd
  have hg : Tendsto (fun n => (drift (d n) m:ℂ)) atTop (𝓝 ((entry m:ℂ)^2)) := by
    have hh := (hf.pow 2).add ((speed_zero.comp hd).pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hh
    rw [← ofReal_pow]
    exact continuous_ofReal.continuousAt.tendsto.comp hh
  exact (((finite_orbit (to_cusp hd hu) hv m).sub_const (1/2)).sub
    (continuous_ofReal.continuousAt.tendsto.comp hf)).div hg
      (pow_ne_zero _ (ofReal_ne_zero.mpr (entry_estimate m).2.ne))

end LeanLibrary.MiddleIterates
