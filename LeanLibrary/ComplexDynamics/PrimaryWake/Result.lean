module

public import LeanLibrary.ComplexDynamics.PrimaryWake.Power
public import LeanLibrary.ComplexDynamics.PrimaryWake.Match
public import LeanLibrary.ComplexDynamics.PrimaryWake.Identify
public import LeanLibrary.ComplexDynamics.PrimaryWake.Witness
public import LeanLibrary.ComplexDynamics.PrimaryWake.Domain
public import LeanLibrary.ComplexDynamics.PrimaryWake.Close

public section
noncomputable section

namespace LeanLibrary.PrimaryWake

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
open LeanLibrary.PrimaryArc
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks

variable {a t : ℝ} {m : ℕ} {b : ℂ} {H : Set ℂ}

theorem primary_wake (hp : 1 < m+1) (hb : IsPrimitiveRoot b (m+1))
    (h : fullPortrait b (m+1) H) (ha : MinimumArc (primaryAccess b) a t) :
    WakeData a t m (cardioidParam b) ∧ limbThrough H ⊆ openWake a t (cardioidParam b) ∧
    attachedSide b H ⊆ closedWake a t (cardioidParam b) := by
  obtain ⟨r,hw⟩ := wake_from_child hp hb h ha (fun _ _ => fixed_expanding (Nat.succ_pos m))
  have hi := limb_in_wake hp hb h hw
    (fun _ _ hx => match_pair ha hx (fixed_expanding (Nat.succ_pos m) hx.fixed hx.repelling))
  have he := root_by_closure hw ((component_in_limb hp h).trans hi)
    (rooted_region h.1).2.2.2 (primitive_norm (Nat.succ_pos m) hb)
  subst r
  exact ⟨hw,hi,closed_limb_in_wake hw hi⟩

theorem primary_parameter_pair (hp : 1 < m+1) (hb : IsPrimitiveRoot b (m+1)) :
    ∃ a t, MinimumArc (primaryAccess b) a t ∧
      ParameterLands (direction a) (cardioidParam b) ∧ ParameterLands (direction t) (cardioidParam b) ∧
      CharacteristicGap (cardioidParam b) (seriesAt (cardioidParam b)) (b/2) a t m := by
  obtain ⟨a,t,ha⟩ := primary_minimum hp hb
  obtain ⟨_,h,_⟩ := unique_primary_component hp hb
  have hw := (primary_wake hp hb h ha).1
  exact ⟨a,t,ha,hw.left,hw.right,root_gap hp hb ha⟩

end LeanLibrary.PrimaryWake
