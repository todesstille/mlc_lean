module

public import LeanLibrary.ComplexDynamics.RightAccess.Cutoff

/-! RightAccess — Reference. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RightAccess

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


open LeanLibrary.LeftRay LeanLibrary.RealPassage LeanLibrary.TransitGreen LeanLibrary.TransitOrigin LeanLibrary.FlightVariation
open LeanLibrary.ParameterRoots LeanLibrary.CuspInterior

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.FlightTransport
open LeanLibrary.LiftedFamily LeanLibrary.CriticalShot LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

variable {B : ℝ} {d : ℕ → ℕ} {v : ℕ → ℂ} {ρ : ℕ → ℝ}

theorem real_start (j : ℕ) (hn : 0 < parameterHeight (reference n)) :
    upperRay (reference n) 1 (start j n) = (quadraticMap (reference n))^[j] (reference n) := by
  have he : reference n ∈ CriticalCoordinate.escapingParameters :=
    fun h => hn.ne' ((height_membership _).mpr h)
  have hi : (reference n).im = 0 := by simp [reference,pow_two]
  have hr : 0 < (reference n).re := by
    simp [reference,pow_two]
    nlinarith [sq_nonneg (speed n)]
  have hh : potential (reference n) 0 < parameterHeight (reference n) := by
    linarith [(critical_height (reference n)).1]
  have hu : CriticalCoordinate.parameterCoord (reference n) =
      radiusPoint 1 (parameterHeight (reference n)) := by
    rw [RealCoordinate.positive_coord he hi hr,CriticalCoordinate.parameter_modulus he,
      radiusPoint,one_mul]
  have hf := upper_iterate (norm_one (α := ℂ)) hh j
  rw [upper_critical he hu,squareIter,one_pow] at hf
  exact hf.symm

theorem real_start_limit (j : ℕ) :
    Tendsto (fun n => upperRay (reference n) 1 (start j n))
      atTop (𝓝 ((quadraticMap (1/4))^[j] (1/4))) := by
  have ht : Tendsto reference atTop (𝓝 (1/4)) :=
    (sample_limit phase_limit).congr (fun n => (reference_eq n).symm)
  have hc : Continuous (fun c : ℂ => (quadraticMap c)^[j] c) := by
    induction j with
    | zero => exact continuous_id
    | succ k ih =>
      simp only [iterate_succ_apply',quadraticMap]
      exact (ih.pow 2).add continuous_id
  exact (hc.continuousAt.tendsto.comp ht).congr'
    (real_positive.mono fun _ h => (real_start j h).symm)

theorem inside (j : ℕ) : (quadraticMap (1/4))^[j] (1/4) ∈ interior (filled (1/4)) := by
  rw [interior_basin]
  refine ⟨0,?_⟩
  have h := IncomingBasin.standard (j+1)
  simp only [IncomingBasin.recPos,IncomingBasin.centered,iterate_succ_apply,
    show quadraticMap (1/4) 0 = 1/4 by simp [quadraticMap]] at h
  simp only [IncomingBasin.recPos,IncomingBasin.centered,iterate_zero_apply]
  linarith [Nat.cast_nonneg (α := ℝ) (j+1)]

end LeanLibrary.RightAccess
