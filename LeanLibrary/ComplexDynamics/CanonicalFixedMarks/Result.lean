module

public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Beta
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Alpha
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Cusp
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Repelling
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Branch
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Agreement
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Germs
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Complement
public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Multiplier

public section
noncomputable section

namespace LeanLibrary.CanonicalFixedMarks

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding

variable {c : ℂ}

theorem alpha_fixed (hc : c ∈ mandelbrotSet) :
    quadraticMap c (alphaPoint c) = alphaPoint c :=
  other_formula (beta_lands hc).2

theorem canonical_germs (hc : c ∈ mandelbrotSet) (hn : c ≠ 1/4) :
    1 < ‖deriv (quadraticMap c) (betaPoint c)‖ ∧
      ∃ A B, FixedGerms c A B := by
  obtain ⟨hl,hf⟩ := beta_lands hc
  have hr := beta_repelling hc hn hl (fun hd => hn (cusp_of_multiple hf hd))
  obtain ⟨B,hB⟩ := beta_germ hc hl hr
  have he := beta_agrees hB (fun _ hd => (beta_lands hd).1)
  exact ⟨hr,_,B,complement_germ hB he (fun _ _ => other_formula)⟩

theorem multiplier_germ (hc : c ∈ mandelbrotSet) (hn : c ≠ 1/4) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L c ∧ L =ᶠ[𝓝[mandelbrotSet] c] dividingMultiplier ∧
      ∀ᶠ d in 𝓝 c, cardioidParam (L d) = d := by
  obtain ⟨A,B,h⟩ := (canonical_germs hc hn).2
  refine ⟨fun d => 2 * A d,analyticAt_const.mul h.alpha,?_,?_⟩
  · filter_upwards [h.agrees] with d hd
    exact congrArg (fun z : ℂ => 2*z) hd.1
  · filter_upwards [h.fixed] with d hd
    simpa only [deriv_quadraticMap] using (fixed_multiplier_cardioid hd).symm

end LeanLibrary.CanonicalFixedMarks
