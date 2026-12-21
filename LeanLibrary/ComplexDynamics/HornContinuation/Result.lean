module

public import LeanLibrary.ComplexDynamics.HornContinuation.Origin

/-! HornContinuation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornContinuation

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


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

open LeanLibrary.HornNormalization

open LeanLibrary.AbelSeam

theorem turn_limit : Tendsto turn (comap Complex.im atTop) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp_rw [turn_norm]
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b => ?_)
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (b / -(2*Real.pi)))] with z hz
  change -(2*Real.pi)*z.im ≤ b
  rw [mul_comm]
  exact (div_le_iff_of_neg (by have := Real.pi_pos; linarith : -(2*Real.pi)<0)).mp hz

theorem nontrivial : ¬ renorm =ᶠ[𝓝 0] id := by
  intro hi
  have he : ∀ᶠ z : ℂ in comap Complex.im atTop, horn z = z := by
    filter_upwards [turn_limit.eventually hi,upper_end.eventually
      (ball_mem_nhds _ one_pos),tendsto_comap.eventually (eventually_gt_atTop 0)] with z hz hb h
    change renorm (turn z) = turn z at hz
    rw [semiconjugacy (domain (Or.inl h))] at hz
    have hh := abs_lt.mp ((abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp hb))
    by_contra hn
    apply turn_ne hh.1 hh.2 (sub_ne_zero.mpr hn)
    rw [turn,mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact hz
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_comap.mp he)
  let t : ℂ := ↑(|B|+1)*I
  have h : B < t.im := by simp [t]; linarith [le_abs_self B]
  apply not_identity (t := t) (domain (Or.inl (by simp [t]; positivity)))
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with z hz
  exact hB z.im (le_of_lt hz) z rfl

/-- The nonidentity parabolic germ in the specified critical coordinates.
The multiplicity is not asserted here. -/
theorem parabolic : AnalyticAt ℂ renorm 0 ∧ renorm 0 = 0 ∧
    HasDerivAt renorm 1 0 ∧ ¬ renorm =ᶠ[𝓝 0] id :=
  ⟨at_origin,renorm_zero,multiplier,nontrivial⟩

end LeanLibrary.HornContinuation
