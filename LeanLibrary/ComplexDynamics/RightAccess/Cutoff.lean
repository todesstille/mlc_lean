module

public import LeanLibrary.ComplexDynamics.RightAccess.Compare

/-! RightAccess — Cutoff. -/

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

/-- Start the zero ray at a fixed forward iterate of the real critical value.
The same height is used on the entire phase disk. -/
def start (j n : ℕ) := (2:ℝ)^j * parameterHeight (reference n)

theorem real_limit : Tendsto (fun n => (2:ℝ)^n * parameterHeight (reference n))
    atTop (𝓝 (green base)) := by
  simp only [reference_eq,sample]
  exact moving_green tendsto_id phase_limit

theorem real_positive : ∀ᶠ n in atTop, 0 < parameterHeight (reference n) := by
  filter_upwards [real_limit.eventually (lt_mem_nhds (positive_line on_real_line))] with i hi
  exact pos_of_mul_pos_right hi (by positivity)

theorem start_small (j : ℕ) : Tendsto (start j) atTop (𝓝 0) := by
  have ha := real_limit.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have h (n : ℕ) (u : ℝ) : 2^n * u / 2^n = u := mul_div_cancel_left₀ u (by positivity)
  simp only [h] at ha
  have hb := ha.const_mul ((2:ℝ)^j)
  rw [mul_zero] at hb
  exact hb

theorem cutoff (B : ℝ) : ∃ j, ∀ᶠ n in atTop, free B n (start j n) := by
  have hk := isCompact_closedBall (0:ℂ) B
  obtain ⟨C,hC⟩ := (hk.image continuous_green).bddAbove
  have hg := positive_line on_real_line
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((C+1)/green base) (by norm_num : (1:ℝ)<2)
  replace hj := (div_lt_iff₀ hg).mp hj
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    full_limit.tendstoLocallyUniformlyOn
  refine ⟨j,?_⟩
  filter_upwards [(real_limit.const_mul ((2:ℝ)^j)).eventually (lt_mem_nhds hj),
    Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with n hn he
  intro t ht
  have hi := ball_subset_closedBall ht
  have h := he _ hi
  rw [Real.dist_eq] at h
  have hb : green t ≤ C := hC (mem_image_of_mem _ hi)
  have hl : scaled n t < 2^j * (2^n * parameterHeight (reference n)) :=
    lt_trans (show scaled n t < C+1 by linarith [(abs_lt.mp h).1]) hn
  unfold scaled at hl
  rw [mul_left_comm ((2:ℝ)^j),mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^n)] at hl
  have hp : 0 ≤ potential (plane n t) 0 := Polynomial.dynamicalGreen_nonneg (by simp) _
  exact lt_of_le_of_lt (by linarith [(critical_height (plane n t)).1]) hl

end LeanLibrary.RightAccess
