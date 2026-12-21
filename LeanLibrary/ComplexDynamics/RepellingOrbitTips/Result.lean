module

public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Cyclic
public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Iterate
public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Critical
public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Angle
public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Neutral
public import LeanLibrary.ComplexDynamics.RepellingOrbitTips.Exclude

public section
noncomputable section

namespace LeanLibrary.RepellingOrbitTips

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
open LeanLibrary.AngleItinerary
open LeanLibrary.ItineraryCriterion
open LeanLibrary.CharacteristicGap LeanLibrary.OrientedSectors LeanLibrary.ExteriorSector
open LeanLibrary.SectorProbe LeanLibrary.SectorCoordinates
open LeanLibrary.OutsideGap
open LeanLibrary.OrbitCut LeanLibrary.ClosedRay LeanLibrary.SectorDoubling
open LeanLibrary.GapParameters
open LeanLibrary.GapComponent
open LeanLibrary.RayOrder
open LeanLibrary.ClosedParameters
open LeanLibrary.WindowFrontier
open LeanLibrary.TraceSeparator
open LeanLibrary.WindowLogarithm
open LeanLibrary.CommonParameterTip
open LeanLibrary.NoIsolatedTips
open LeanLibrary.WakeBoundary
open LeanLibrary.PairComplement
open LeanLibrary.TwoWakeSides
open LeanLibrary.PrimaryRayPeriod LeanLibrary.DistinctLandingDensity

variable {p : ℕ} {c x u v : ℂ}

theorem repelling_orbit_data (hp : 0 < p) (hx : IsPeriodicPt (quadraticMap c) p x)
    (hd : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) :
    AvoidsZero c x ∧ ∀ i : ℕ, 1 < ‖deriv ((quadraticMap c)^[p]) ((quadraticMap c)^[i] x)‖ := by
  have he : ∀ i : ℕ, 1 < ‖deriv ((quadraticMap c)^[p]) ((quadraticMap c)^[i] x)‖ :=
    fun i => by rw [orbit_derivative hx (fun _ hy => cyclic_derivative hp hy) i]; exact hd
  refine ⟨?_,he⟩
  intro i hi
  have hn := he i
  rw [hi] at hn
  exact critical_not_expanding hp hn

theorem marked_off_tips (hc : c ∈ mandelbrotSet) (hp : 0 < p)
    (hu : periodicDirection p u) (hv : periodicDirection p v) (hm : MarkedPair c u v p) :
    c ∉ rayTips (pairOrbit p u v) := by
  obtain ⟨x,hl,hr,hd⟩ := hm
  have he := (repelling_orbit_data hp (periodic_end hc hu.1 hu.2 hl) hd).2
  exact two_orbits_excluded
    (fun i => tip_contradiction hp (image_periodic hu i)
      (lands_forward hc hu.1 hl i (scale_tendsto i)) (he i))
    (fun i => tip_contradiction hp (image_periodic hv i)
      (lands_forward hc hv.1 hr i (scale_tendsto i)) (he i))

end LeanLibrary.RepellingOrbitTips
