module

public import LeanLibrary.ComplexDynamics.ClosedWake.WakeOpen
public import LeanLibrary.ComplexDynamics.ClosedWake.Frontier
public import LeanLibrary.ComplexDynamics.ClosedWake.Closure
public import LeanLibrary.ComplexDynamics.ClosedWake.Collapse
public import LeanLibrary.ComplexDynamics.ClosedWake.Image
public import LeanLibrary.ComplexDynamics.ClosedWake.Separation
public import LeanLibrary.ComplexDynamics.ClosedWake.Zero

public section
noncomputable section

namespace LeanLibrary.ClosedWake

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

variable {a b : ℝ} {m : ℕ} {r : ℂ}

theorem wake_formula (h : WakeData a b m r) :
    closedWake a b r = insert r (mandelbrotSet ∩ openWake a b r) :=
  closed_side_formula (wake_open h) (root_in_plane h)

theorem closed_wake_continuum (h : WakeData a b m r) :
    IsCompact (closedWake a b r) ∧ IsConnected (closedWake a b r) := by
  rw [wake_formula h, ← collapse_image (root_in_plane h)]
  exact ⟨isCompact_mandelbrotSet.image_of_continuousOn (collapse_continuous (root_in_plane h)),
    mandelbrot_connected.image _ (collapse_continuous (root_in_plane h))⟩

theorem wake_milnor_side (h : WakeData a b m r) :
    (0:ℂ) ∈ otherWake a b r ∧ Disjoint (openWake a b r) (closure mainCardioid) := by
  have hn : ∀ d ∈ closure mainCardioid, d ∉ openWake a b r := fun _ hd => wake_misses_cardioid h hd
  exact ⟨zero_other_side h (hn _ (subset_closure zero_mem_mainCardioid)),
    Set.disjoint_left.mpr (fun _ hw hd => hn _ hd hw)⟩

end LeanLibrary.ClosedWake
