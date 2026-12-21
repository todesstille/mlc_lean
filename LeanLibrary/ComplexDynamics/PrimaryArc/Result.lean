module

public import LeanLibrary.ComplexDynamics.PrimaryArc.Choose
public import LeanLibrary.ComplexDynamics.PrimaryArc.Access
public import LeanLibrary.ComplexDynamics.PrimaryArc.Orbit
public import LeanLibrary.ComplexDynamics.PrimaryArc.Avoid
public import LeanLibrary.ComplexDynamics.PrimaryArc.Previous
public import LeanLibrary.ComplexDynamics.PrimaryArc.Realize
public import LeanLibrary.ComplexDynamics.PrimaryArc.Nonzero

public section
noncomputable section

namespace LeanLibrary.PrimaryArc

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
open LeanLibrary.RepellingOrbitTips
open LeanLibrary.MarkedWake
open LeanLibrary.CardioidPortrait
open LeanLibrary.ClosedWake
open LeanLibrary.WakePeriods
open LeanLibrary.CentralWindows
open LeanLibrary.MinimumArc
open LeanLibrary.ChildRayPortrait LeanLibrary.PrimaryComponent LeanLibrary.FullPrimaryPortrait
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.PrimaryLimbPortrait LeanLibrary.PrimaryLimbComponent
open LeanLibrary.PeriodicSpacing LeanLibrary.PrimaryFourRays LeanLibrary.LimbPinching
open LeanLibrary.RootRaySpecialization LeanLibrary.MarkedRayTransport

variable {a t : ℝ} {b c x : ℂ} {m : ℕ}

theorem arc_realization (hp : 1 < m+1) (hb : IsPrimitiveRoot b (m+1))
    (h : MinimumArc (primaryAccess b) a t)
    (hc : c ∈ mandelbrotSet) (hf : quadraticMap c x = x) (hn : x ≠ 0)
    (he : fixedAccess c x = primaryAccess b) :
    CharacteristicGap c (seriesAt c) x a t m := by
  have ha := primary_exact_access hp hb h.left
  have ht := primary_exact_access hp hb h.right
  have hs : ∀ u ∈ primaryAccess b, ∀ i, squareIter i u ∈ primaryAccess b :=
    fun _ hu => primary_forward hp hb hu
  exact ⟨fixed_pair_of_access h hc hf hn he,h.lower,h.upper,
    (angle_power _ _).trans ha.1.2,(angle_power _ _).trans ht.1.2,period_first ha,
    fun i _ => minimum_avoids h hs i,minimum_previous h hs m⟩

theorem root_gap (hp : 1 < m+1) (hb : IsPrimitiveRoot b (m+1))
    (h : MinimumArc (primaryAccess b) a t) :
    CharacteristicGap (cardioidParam b) (seriesAt (cardioidParam b)) (b/2) a t m := by
  obtain ⟨hc,hf,hn,_⟩ := primitive_witness (Nat.succ_pos m) hb
  exact arc_realization hp hb h hc hf hn rfl

end LeanLibrary.PrimaryArc
