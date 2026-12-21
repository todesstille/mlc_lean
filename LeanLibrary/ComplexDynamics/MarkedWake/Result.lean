module

public import LeanLibrary.ComplexDynamics.MarkedWake.Choose
public import LeanLibrary.ComplexDynamics.MarkedWake.Intersect
public import LeanLibrary.ComplexDynamics.MarkedWake.Converse
public import LeanLibrary.ComplexDynamics.MarkedWake.Forward
public import LeanLibrary.ComplexDynamics.MarkedWake.Mark
public import LeanLibrary.ComplexDynamics.MarkedWake.Reconstruct

public section
noncomputable section

namespace LeanLibrary.MarkedWake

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

variable {a b : ℝ} {m : ℕ} {r d : ℂ}

theorem wake_pair_iff (h : WakeData a b m r) :
    d ∈ openWake a b r ↔ d ∈ freeParameters (gapAngles a b m) ∧
      freeTip d (direction a) = freeTip d (direction b) := by
  obtain ⟨c,x,g,hg,hr⟩ := h.witness
  rw [wake_identification hg hr h.left h.right]
  constructor
  · exact fun hd => ⟨connectedComponentIn_subset _ _ hd,component_pair hg hr hd⟩
  · rintro ⟨hd,he⟩
    obtain ⟨_,hz,hw⟩ := pair_component hg hr hd he
    exact part_intersection hd hz hw

theorem marked_wake_iff (h : WakeData a b m r) (hd : d ∈ mandelbrotSet) :
    d ∈ openWake a b r ↔ MarkedPair d (direction a) (direction b) (m+1) := by
  obtain ⟨c,x,g,hg,hr⟩ := h.witness
  have hp := Nat.succ_pos m
  have hu := period_of_return hg.leftReturn
  have hv := period_of_return hg.rightReturn
  obtain ⟨hl,hk⟩ := pair_members (direction a) (direction b) hp
  rw [wake_pair_iff h]
  constructor
  · exact fun ⟨hf,he⟩ => free_mark (gap_cuts hg) hl hk hp hu.2 hf hd he
  · intro hm
    have hf := (free_inside (gap_cuts hg) hd).mpr (marked_off_tips hd hp hu hv hm)
    obtain ⟨y,hy,hz,_⟩ := hm
    exact ⟨hf,(inside_coincidence (gap_cuts hg) hf hd hl hk).mp ⟨y,hy,hz⟩⟩

theorem gap_in_wake (h : WakeData a b m r) (hd : d ∈ mandelbrotSet) (hw : d ∈ openWake a b r) :
    ∃ x, CharacteristicGap d (seriesAt d) x a b m ∧ 1 < ‖deriv ((quadraticMap d)^[m+1]) x‖ := by
  obtain ⟨_,_,_,hg,_⟩ := h.witness
  obtain ⟨x,hl,hr,he⟩ := (marked_wake_iff h hd).mp hw
  exact ⟨x,gap_at_mark hg hd hl hr he,he⟩

end LeanLibrary.MarkedWake
