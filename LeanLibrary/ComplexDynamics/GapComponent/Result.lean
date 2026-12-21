module

public import LeanLibrary.ComplexDynamics.GapComponent.Free
public import LeanLibrary.ComplexDynamics.GapComponent.Join
public import LeanLibrary.ComplexDynamics.GapComponent.Direction
public import LeanLibrary.ComplexDynamics.GapComponent.Realized
public import LeanLibrary.ComplexDynamics.GapComponent.Recover
public import LeanLibrary.ComplexDynamics.GapComponent.Interior

public section
noncomputable section

namespace LeanLibrary.GapComponent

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

variable {a b : ℝ} {m : ℕ} {c d x w : ℂ} {g : ℂ → ℂ}

theorem whole_window (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) :
    parameterWindow a b ⊆ freePart (gapAngles a b m) c := by
  have hc := (free_inside (gap_cuts h) h.landing.parameter).mpr hr
  obtain ⟨u,hu,hn,hm⟩ := part_ray (gap_cuts h) hc
  exact window_component (itinerary_inside h hu hn (gap_matches h hr hu hn hm)) (window_free h) hm

theorem exterior_window_iff (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (he : d ∈ escapingParameters) :
    d ∈ freePart (gapAngles a b m) c ↔ paramPhase d ∈ gapArc a b := by
  constructor
  · intro hd
    obtain ⟨hw,hn,hm⟩ := external_in_part (gap_cuts h) hd he
    exact itinerary_inside h hw hn (gap_matches h hr hw hn hm)
  · intro hw
    exact whole_window h hr ((window_membership he).mpr hw)

theorem gap_itinerary_iff (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (hw : ‖w‖ = 1) (hn : w ∉ gapAngles a b m) :
    sameItinerary w (direction a) (direction b) ↔ w ∈ gapArc a b := by
  refine ⟨itinerary_inside h hw hn,?_⟩
  intro hi
  exact gap_matches h hr hw hn (fun t ht => whole_window h hr ⟨w,hi,t,ht,rfl⟩)

end LeanLibrary.GapComponent
