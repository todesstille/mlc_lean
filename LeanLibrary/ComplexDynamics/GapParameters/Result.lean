module

public import LeanLibrary.ComplexDynamics.GapParameters.Periodic
public import LeanLibrary.ComplexDynamics.GapParameters.Gap
public import LeanLibrary.ComplexDynamics.GapParameters.Ends
public import LeanLibrary.ComplexDynamics.GapParameters.Lift
public import LeanLibrary.ComplexDynamics.GapParameters.Normalize
public import LeanLibrary.ComplexDynamics.GapParameters.Continuous

public section
noncomputable section

namespace LeanLibrary.GapParameters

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

variable {a b : ℝ} {m : ℕ} {c x w : ℂ} {g : ℂ → ℂ}

theorem gap_cuts (h : CharacteristicGap c g x a b m) : FiniteCuts (gapAngles a b m) :=
  pair_cuts (Nat.succ_pos m) (period_of_return h.leftReturn) (period_of_return h.rightReturn)

theorem gap_excludes (h : CharacteristicGap c g x a b m) (hw : w ∈ gapArc a b) :
    ‖w‖ = 1 ∧ w ∉ gapAngles a b m := by
  obtain ⟨t,ht,rfl⟩ := hw
  exact ⟨direction_norm t,angle_free h ht⟩

theorem itinerary_inside (h : CharacteristicGap c g x a b m) (hw : ‖w‖ = 1)
    (hn : w ∉ gapAngles a b m) (hi : sameItinerary w (direction a) (direction b)) :
    w ∈ gapArc a b := by
  obtain ⟨hl,hr⟩ := ends_avoided hn
  obtain ⟨t,ht,rfl,hne⟩ := lift_off_ends hw hl hr
  rcases lt_or_gt_of_ne hne with hb | hb
  · exact ⟨t,⟨ht.1,hb⟩,rfl⟩
  · exact (excluded_direction h hb ht.2 hl hr hi).elim

theorem gap_together (h : CharacteristicGap c g x a b m) : together c (direction a) (direction b) :=
  ⟨x,chart_independent h.landing.parameter h.landing.left,
    chart_independent h.landing.parameter h.landing.right⟩

end LeanLibrary.GapParameters
