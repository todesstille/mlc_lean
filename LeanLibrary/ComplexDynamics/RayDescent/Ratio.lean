module

public import LeanLibrary.ComplexDynamics.ExitPhase.Result

/-! Physical ray lifting at arbitrarily late returns, following Kapiamba (v1), §6. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

/-- The iterate at which two orbits coincide can depend on the point. -/
def meet (c z w : ℂ) : Prop := ∃ j : ℕ, (quadraticMap c)^[j] z = (quadraticMap c)^[j] w

theorem height_eq (he : meet c z w) : potential c z = potential c w := by
  obtain ⟨j,hj⟩ := he
  apply mul_left_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity)
  rw [← quadratic_height,← quadratic_height,hj]

theorem power_ratio (j : ℕ) :
    highIter c j z / highIter c j w = (z/w)^(2^j) := by
  induction j with
  | zero => simp [highIter]
  | succ j ih =>
    rw [pow_succ,pow_mul,← ih]
    have hn : (basinRadius c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (basin_range c).1.ne'
    unfold highIter
    rw [iterate_succ_apply',iterate_succ_apply',radiusStep,radiusStep]
    rw [div_pow,mul_div_mul_left _ _ hn]

theorem phase_ratio (hz : z ∈ aboveCritical c) (hw : w ∈ aboveCritical c) (he : meet c z w) :
    ∃ j : ℕ, (highInput c z / highInput c w)^(2^j) = 1 := by
  obtain ⟨j,hj⟩ := he
  obtain ⟨ha,hza⟩ := input_data hz
  obtain ⟨hb,hwb⟩ := input_data hw
  refine ⟨j,?_⟩
  have hh := (high_bijection c).injOn (step_domain c ha j) (step_domain c hb j)
  rw [← power_ratio (c := c)]
  have hi : highIter c j (highInput c z) = highIter c j (highInput c w) := by
    apply hh
    rw [← high_iterate (basin_series c) ha,← high_iterate (basin_series c) hb,hza,hwb,hj]
  rw [hi,div_self (step_domain c hb j).2]

theorem countable : {v : ℂ | ∃ j : ℕ, v^(2^j) = 1}.Countable := by
  rw [ofPred_exists]
  refine countable_iUnion fun j => ?_
  have h := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (show 0 < (2:ℕ)^j by positivity) (1:ℂ))
  simpa [Polynomial.IsRoot,sub_eq_zero] using h.countable

end LeanLibrary.RayDescent
