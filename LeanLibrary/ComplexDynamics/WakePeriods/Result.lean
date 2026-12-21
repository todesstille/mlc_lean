module

public import LeanLibrary.ComplexDynamics.WakePeriods.Directions
public import LeanLibrary.ComplexDynamics.WakePeriods.SamePiece
public import LeanLibrary.ComplexDynamics.WakePeriods.Period
public import LeanLibrary.ComplexDynamics.WakePeriods.Least
public import LeanLibrary.ComplexDynamics.WakePeriods.Repelling
public import LeanLibrary.ComplexDynamics.WakePeriods.Branch
public import LeanLibrary.ComplexDynamics.WakePeriods.Parameter

public section
noncomputable section

namespace LeanLibrary.WakePeriods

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

variable {a b : ℝ} {m p : ℕ} {r c d : ℂ}

theorem wake_exact_period (h : WakeData a b m r)
    (hc : c ∈ openWake a b r) (hd : d ∈ openWake a b r) :
    minimalPeriod (quadraticMap c) (wakeMark a c) =
      minimalPeriod (quadraticMap d) (wakeMark a d) := by
  obtain ⟨hk,hu,he⟩ := cut_directions h
  have hf := ((wake_pair_iff h).mp hc).1
  have hg := ((wake_pair_iff h).mp hd).1
  apply same_minimal
  intro n
  have hv := angle_iterate hk.system hu n
  exact (return_by_pair hk hu hf n).trans ((free_pair_iff hk hf (wake_piece h hc hd)
    (Nat.succ_pos m) hu hv (he _ hu).2 (he _ hv).2).trans (return_by_pair hk hu hg n).symm)

theorem marked_multiplier (h : WakeData a b m r)
    (hc : c ∈ openWake a b r) (hp : minimalPeriod (quadraticMap c) (wakeMark a c) = p) :
    AnalyticOnNhd ℂ (wakeMark a) (openWake a b r) ∧
    AnalyticOnNhd ℂ (wakeMultiplier a p) (openWake a b r) ∧
    ∀ d ∈ openWake a b r, minimalPeriod (quadraticMap d) (wakeMark a d) = p ∧
      1 < ‖wakeMultiplier a p d‖ := by
  obtain ⟨hk,hu,he⟩ := cut_directions h
  have ha := mark_analytic h hk hu
  refine ⟨ha,fun d hd => branch_multiplier (ha d hd) p,?_⟩
  intro d hd
  have hq := (wake_exact_period h hd hc).trans hp
  have hf := ((wake_pair_iff h).mp hd).1
  exact ⟨hq,short_return_repels hq (free_periodic hk hu hf (he _ hu).2)
    (free_repelling hk hu hf (Nat.succ_pos m) (he _ hu).2)⟩

end LeanLibrary.WakePeriods
