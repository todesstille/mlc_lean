module

public import LeanLibrary.ComplexDynamics.RayAgreement.Restrict
public import LeanLibrary.ComplexDynamics.RayAgreement.Start
public import LeanLibrary.ComplexDynamics.RayAgreement.Double
public import LeanLibrary.ComplexDynamics.RayAgreement.Cut
public import LeanLibrary.ComplexDynamics.RayAgreement.Threshold
public import LeanLibrary.ComplexDynamics.RayAgreement.Choice

public section
noncomputable section

namespace LeanLibrary.RayAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua
open LeanLibrary.MandelbrotConnected
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.BottcherUniqueness LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions LeanLibrary.ParabolicRoots LeanLibrary.PeriodicLanding
open LeanLibrary.ParameterRays
open LeanLibrary.UpperRayContinuity
open LeanLibrary.UpperRayBarrier
open LeanLibrary.ParabolicRayLimit
open LeanLibrary.RationalLanding LeanLibrary.PeriodicDirections
open LeanLibrary.PeriodicParameterLanding
open LeanLibrary.RightRoot
open LeanLibrary.DeepApproximation
open LeanLibrary.HighRayAnalyticity
open LeanLibrary.HighRayLevels
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent

variable {U V A B : Set ℂ} {c u : ℂ} {a b t : ℝ} {F G : ℂ → ℂ × ℝ → ℂ}

theorem family_agreement (hs : angularSystem A) (hk : angularSystem B)
    (hf : RaysAbove U A a F) (hg : RaysAbove V B b G) (hc : c ∈ U) (hd : c ∈ V)
    (ha : 0 < a) (hu : u ∈ A) (hv : u ∈ B) (ht : a < t) (ht' : b < t) :
    F u (c,t) = G u (c,t) := by
  obtain ⟨L,hL,hcL⟩ := agreement_threshold c
  have he (n : ℕ) : CoincideAbove A B c a b (L*thinLevel n) F G := by
    induction n with
    | zero =>
      simp only [thinLevel,pow_zero,mul_one]
      exact same_high hf hg hc hd hcL
    | succ n ih =>
      rw [cutoff_succ]
      exact same_half hf hg hc hd
        (fun _ hx hy _ hw hw' => same_double hs hk hf hg hc hd ha ih hx hy hw hw')
        (fun _ hx => restrict_sheet (hf.1 _ hx) (le_max_left _ _))
  obtain ⟨n,hn⟩ := small_cutoff (ha.trans ht) (cutoff_data hL).2
  exact he n u hu hv t ht ht' hn

theorem full_ray_eq (hs : angularSystem A) (hf : RaysAbove U A a F) (ha : 0 < a)
    (hc : c ∈ U) (hu : u ∈ A) (ht : a < t) :
    fullRay c u t = F u (c,t) := by
  apply chosen_ray ⟨U,A,a,F,hs,hf,ha,hc,hu,ht,rfl⟩
  rintro _ ⟨V,B,b,G,hk,hg,hb,hd,hv,ht',rfl⟩
  exact family_agreement hk hs hg hf hd hc hb hv hu ht' ht

end LeanLibrary.RayAgreement
