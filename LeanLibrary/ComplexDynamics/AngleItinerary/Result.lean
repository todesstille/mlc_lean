module

public import LeanLibrary.ComplexDynamics.AngleItinerary.Unit
public import LeanLibrary.ComplexDynamics.AngleItinerary.Expand
public import LeanLibrary.ComplexDynamics.AngleItinerary.Pair
public import LeanLibrary.ComplexDynamics.AngleItinerary.Cycle
public import LeanLibrary.ComplexDynamics.AngleItinerary.Iterate
public import LeanLibrary.ComplexDynamics.AngleItinerary.Return
public import LeanLibrary.ComplexDynamics.AngleItinerary.All

public section
noncomputable section

namespace LeanLibrary.AngleItinerary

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
open LeanLibrary.RayAgreement
open LeanLibrary.CompleteRays
open LeanLibrary.FarParameter
open LeanLibrary.FarSeparation
open LeanLibrary.FarLanding
open LeanLibrary.FiniteRayCuts
open LeanLibrary.FreeComponents
open LeanLibrary.RayNormalFamily
open LeanLibrary.FreeLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.MultiplierComparison LeanLibrary.AnalyticLanding
open LeanLibrary.FreePeriodicReturn
open LeanLibrary.FreeRepulsion
open LeanLibrary.FixedRayCycle
open LeanLibrary.FreePortrait
open LeanLibrary.HighRayError
open LeanLibrary.FarAsymptotic
open LeanLibrary.SlitEstimate
open LeanLibrary.FarTipLimit

variable {A : Set ℂ} {u v w c : ℂ} {p : ℕ}

theorem eventually_expand (h : FiniteCuts A) (hu : u ∈ A) (hv : v ∈ A)
    (hw : ‖w‖ = 1) (hn : w ∉ A) (hs : sameItinerary w u v) (p : ℕ) :
    ∀ᶠ H in atTop, ∀ n : ℕ, n < p →
      1 < ‖tipAt (parameterRay w H) u n + tipAt (parameterRay w H) v n‖ := by
  apply finite_prefix (P := fun H n =>
    1 < ‖tipAt (parameterRay w H) u n + tipAt (parameterRay w H) v n‖)
  intro n
  have ha := angle_iterate h.system hu n
  have hb := angle_iterate h.system hv n
  have hl := far_tip_limit h hb hw hn
  rw [← hs n] at hl
  exact sum_grows (x := fun H => tipAt (parameterRay w H) u n)
    (y := fun H => tipAt (parameterRay w H) v n)
    (r := fun H => basinRadius (parameterRay w H))
    (angular_unit hw (h.system.1 _ ha)) (far_tip_limit h ha hw hn) hl (far_radius_limit hw)

theorem coincidence_of_expansion (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (hu : u ∈ A) (hv : v ∈ A) (hp : 0 < p) (heu : squareIter p u = u)
    (hev : squareIter p v = v) (hs : ∀ n : ℕ, n < p → 1 < ‖tipAt c u n + tipAt c v n‖) :
    freeTip c u = freeTip c v := by
  have he := no_expanding_cycle (x := tipAt c u) (y := tipAt c v) hp
    (tip_at_return c heu) (tip_at_return c hev) (fun i hi hn => by
      rw [← tip_at_step h hc hu, ← tip_at_step h hc hv]
      exact expanding_pair hn (hs i hi))
  simpa [tipAt,squareIter] using he

end LeanLibrary.AngleItinerary
