module

public import LeanLibrary.ComplexDynamics.TransitSlit.Result

/-! Recovering the marked clock from matches on the quotient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}

/-- Distinct directions in a periodic orbit stay distinct after any
common number of forward steps. -/
theorem cancel_steps (hq : 0 < q) (hu : periodicDirection q u) (hv : periodicDirection q v)
    (he : squareIter i u = squareIter i v) : u = v := by
  induction i with
  | zero => simpa [squareIter] using he
  | succ i ih =>
    refine ih (power_injective hq (iterated_direction hu i) (iterated_direction hv i)
      (fun a => power_add a _ _) ?_)
    rwa [← power_add,← power_add,add_comm]

theorem exact_steps (hq : 0 < q) (hu : exactDirection q u) (i : ℕ) :
    exactDirection q (squareIter i u) := by
  refine ⟨iterated_direction hu.1 i,fun k hk hm he => hu.2 k hk hm ?_⟩
  apply cancel_steps hq (iterated_direction hu.1 k) hu.1 (i := i)
  rwa [← power_add,add_comm,power_add]

theorem exact_sides (hq : 1 < q) (ha : a ∈ ({firstAngle q,2*firstAngle q} : Set ℝ)) :
    exactDirection q (direction a) := by
  have hb : exactDirection q (direction (firstAngle q)) := (first_lands hq).1
  rcases ha with rfl|ha
  · exact hb
  rw [mem_singleton_iff.mp ha,CharacteristicGap.angle_double]
  simpa [squareIter] using exact_steps (by omega) hb 1

theorem separate (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : potential c 0 < a) (hb : potential c 0 < b)
    (he : upperRay c u a = upperRay c v b) : u = v ∧ a = b := by
  have ht := (upper_height hu ha).symm.trans ((congrArg (potential c) he).trans (upper_height hv hb))
  subst b
  have hh := (high_bijection c).injOn (upper_input hu ha) (upper_input hv hb) he
  have hn := ofReal_ne_zero.mpr (basin_range c).1.ne'
  rw [rayInput,rayInput,div_left_inj₀ hn,radiusPoint,radiusPoint] at hh
  exact ⟨mul_right_cancel₀ (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hh,rfl⟩

end LeanLibrary.RayClock
