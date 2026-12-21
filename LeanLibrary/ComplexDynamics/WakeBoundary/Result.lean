module

public import LeanLibrary.ComplexDynamics.WakeBoundary.Closed
public import LeanLibrary.ComplexDynamics.WakeBoundary.Include
public import LeanLibrary.ComplexDynamics.WakeBoundary.Edges
public import LeanLibrary.ComplexDynamics.WakeBoundary.Tip
public import LeanLibrary.ComplexDynamics.WakeBoundary.InFrontier
public import LeanLibrary.ComplexDynamics.WakeBoundary.Anchor
public import LeanLibrary.ComplexDynamics.WakeBoundary.Component

public section
noncomputable section

namespace LeanLibrary.WakeBoundary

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

variable {a b : ℝ} {m : ℕ} {c x r : ℂ} {g : ℂ → ℂ}

theorem exact_wake_boundary (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (ha : ParameterLands (direction a) r)
    (hb : ParameterLands (direction b) r) :
    frontier (freePart (gapAngles a b m) c) = wakeBoundary a b r := by
  have hc := (free_inside (gap_cuts h) h.landing.parameter).mpr hr
  have hm := pair_members (direction a) (direction b) (Nat.succ_pos m)
  apply Subset.antisymm
  · exact part_cut_boundary (gap_cuts h) hc (boundary_closed ha hb)
      ((window_frontier h hr).trans (union_subset_union (include_rays a b r) (Subset.refl _)))
  · exact boundary_include_tip isClosed_frontier ha (both_in_frontier
      (free_part_open hc) (free_avoids_trace hm.1) (free_avoids_trace hm.2)
      ((window_edges h.lower).trans (closure_mono (whole_window h hr))))

theorem wake_identification (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (ha : ParameterLands (direction a) r)
    (hb : ParameterLands (direction b) r) :
    openWake a b r = freePart (gapAngles a b m) c :=
  component_from_boundary (free_part_open ((free_inside (gap_cuts h) h.landing.parameter).mpr hr))
    (isPreconnected_connectedComponentIn) (whole_window h hr (anchor_inside h.lower))
    (exact_wake_boundary h hr ha hb)

end LeanLibrary.WakeBoundary
