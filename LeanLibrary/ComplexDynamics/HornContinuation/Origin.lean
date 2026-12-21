module

public import LeanLibrary.ComplexDynamics.HornContinuation.Projection

/-! HornContinuation — Origin. -/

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

theorem high_sheet (hz : z ≠ 0) (ha : ‖z‖ < Real.exp (-(2*Real.pi)*a)) :
    a < (sheet z).im := by
  have hh := turn_norm (sheet z)
  rw [projects hz] at hh
  rw [hh,Real.exp_lt_exp] at ha
  by_contra! h
  nlinarith [Real.pi_pos]

theorem sheet_limit : Tendsto sheet (𝓝[≠] (0:ℂ)) (comap Complex.im atTop) := by
  refine tendsto_comap_iff.mpr (tendsto_atTop.mpr fun b => ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (Real.exp_pos (-(2*Real.pi)*b)))]
    with z hz ht
  exact (high_sheet (mem_compl_singleton_iff.mp hz) (mem_ball_zero_iff.mp ht)).le

theorem multiplier : HasDerivAt renorm 1 0 := by
  have he := (turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp
    (upper_end.comp sheet_limit)
  rw [turn_jet.2.1] at he
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn := mem_compl_singleton_iff.mp hz
  simp only [comp_apply,smul_eq_mul,zero_add,renorm_zero,sub_zero]
  rw [turn,mul_sub,Complex.exp_sub]
  change turn (horn (sheet z)) / turn (sheet z) = z⁻¹ * renorm z
  rw [projects hn,renorm,ite_eq_right hn,div_eq_inv_mul]

theorem local_section (z : ℂ) : ∃ f : ℂ → ℂ, f (turn z) = z ∧
    DifferentiableAt ℂ f (turn z) ∧ ∀ᶠ w in 𝓝 (turn z), turn (f w) = w := by
  have h := (turn_jet.1 z (mem_univ _)).hasStrictDerivAt
  have hn : deriv turn z ≠ 0 := by
    rw [(AbelSeam.turn_deriv z).deriv]
    exact mul_ne_zero kappa_size.2.2 (Complex.exp_ne_zero _)
  exact ⟨_,(h.eventually_left_inverse hn).self_of_nhds,
    (h.to_localInverse hn).hasDerivAt.differentiableAt,h.eventually_right_inverse hn⟩

theorem regular (ht : t ∈ region) : DifferentiableAt ℂ renorm (turn t) := by
  obtain ⟨f,hf,hd,hi⟩ := local_section t
  have h : f (turn t) ∈ region := hf.symm ▸ ht
  have ha := ((turn_jet.1 _ (mem_univ (horn (f (turn t))))).differentiableAt).comp
    (turn t) ((HornNormalization.analytic _ h).differentiableAt.comp _ hd)
  apply ha.congr_of_eventuallyEq
  filter_upwards [hi,hd.continuousAt.eventually (region_open.eventually_mem h)] with z hz hu
  exact (congrArg renorm hz.symm).trans (semiconjugacy hu)

theorem at_origin : AnalyticAt ℂ renorm 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  by_cases hn : z = 0
  · rw [hn]; exact multiplier.differentiableAt
  have hh := high_sheet (a := 0) hn (by simpa using mem_ball_zero_iff.mp hz)
  exact (projects hn) ▸ regular (domain (Or.inl hh))

end LeanLibrary.HornContinuation
