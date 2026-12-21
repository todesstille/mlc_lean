module

public import LeanLibrary.ComplexDynamics.TransitFlip.Obstruction

/-! TransitFlip — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitFlip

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

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

theorem longer (hl : Tendsto l atTop atTop)
    (ht : Tendsto (fun i => q i - (j+1)*l i) atTop atTop)
    (he : ∀ᶠ i in atTop, d i + 1 = q i + l i) (m : ℕ) :
    flips d q j m := by
  let r i := q i - j*l i - m - 1
  refine ⟨r,tendsto_atTop.2 fun n => ?_,tendsto_atTop.2 fun n => ?_,
    tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop (n+m+2))] with i hi
    rw [Nat.succ_mul] at hi
    unfold r
    omega
  · filter_upwards [hl.eventually (eventually_ge_atTop n),he] with i hi hi'
    unfold r
    omega
  · filter_upwards [ht.eventually (eventually_ge_atTop (n+m+2)),he] with i hi hi'
    rw [Nat.succ_mul] at hi
    unfold r
    omega
  · filter_upwards [ht.eventually (eventually_ge_atTop (m+2)),he] with i hi hi'
    refine ⟨j,?_⟩
    rw [Nat.succ_mul] at hi
    rw [hi',Nat.mul_comm (q i+l i),Nat.mul_add,Nat.succ_mul]
    unfold r
    omega

theorem shorter (hl : Tendsto l atTop atTop)
    (ht : Tendsto (fun i => q i - (j+1)*l i) atTop atTop)
    (he : ∀ᶠ i in atTop, d i + 1 + l i = q i) (hj : 0 < j) (m : ℕ) :
    flips d q j m := by
  let r i := j*l i - m - 1
  have hh (i : ℕ) : l i ≤ j*l i := Nat.le_mul_of_pos_left _ hj
  refine ⟨r,tendsto_atTop.2 fun n => ?_,tendsto_atTop.2 fun n => ?_,
    tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [hl.eventually (eventually_ge_atTop (n+m+1))] with i hi
    specialize hh i
    unfold r
    omega
  · filter_upwards [ht.eventually (eventually_ge_atTop (n+1)),he] with i hi hi'
    rw [Nat.succ_mul] at hi
    unfold r
    omega
  · filter_upwards [hl.eventually (eventually_ge_atTop n),he] with i hi hi'
    omega
  · filter_upwards [hl.eventually (eventually_ge_atTop (m+1)),he] with i hi hi'
    refine ⟨j-1,?_⟩
    rw [Nat.sub_add_cancel hj,← hi',Nat.mul_add j _ (l i),Nat.mul_comm j (d i+1)]
    specialize hh i
    unfold r
    omega

theorem tiny (hq : Tendsto q atTop atTop) (hl : Tendsto l atTop atTop)
    (he : ∀ᶠ i in atTop, d i + 1 + l i = q i) (m : ℕ) :
    Tendsto (fun i => TransitWindow.factor (d i) 1 * (2^m * firstAngle (q i))) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hl
  refine (((scale hq).const_mul (2^m)).div_atTop hp).congr' ?_
  filter_upwards [he] with i hi
  rw [TransitWindow.factor,mul_one,comp_apply,← hi,pow_add]
  field_simp

end LeanLibrary.TransitFlip
