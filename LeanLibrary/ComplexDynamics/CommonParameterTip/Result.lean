module

public import LeanLibrary.ComplexDynamics.CommonParameterTip.Loop
public import LeanLibrary.ComplexDynamics.CommonParameterTip.Inside
public import LeanLibrary.ComplexDynamics.CommonParameterTip.Boundary
public import LeanLibrary.ComplexDynamics.CommonParameterTip.Exterior
public import LeanLibrary.ComplexDynamics.CommonParameterTip.Turn
public import LeanLibrary.ComplexDynamics.CommonParameterTip.Flat

public section
noncomputable section

namespace LeanLibrary.CommonParameterTip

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

variable {a b : ℝ} {m : ℕ} {c x y z : ℂ} {g : ℂ → ℂ}

theorem parameter_tips_equal (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (hy : ParameterLands (direction a) y)
    (hz : ParameterLands (direction b) z) : y = z := by
  by_contra hn
  have hk := gap_cuts h
  obtain ⟨ρ,hs⟩ := separate_tips (direction_norm _) (direction_norm _)
    (arc_end_distinct h.lower h.upper) hy hz hn (tips_finite hk) (tips_in_set hk)
  obtain ⟨L,hl,he⟩ := patch_log hs.continuous (separator_boundary hs (window_frontier h hr))
  obtain ⟨hc,hp,ha⟩ := loop_data a
  have h0 := hs.zero _ ha
  have h1 := hs.one _ (loop_data b).2.2
  have hm := loop_sector (fun _ hd => exterior_window_iff h hr hd)
  exact loop_change h.lower hc hs.continuous hl he (inside_patch hm h0 h1) h0 h1
    (loop_flat h.upper hc hp hl he (outside_patch ρ hm))

theorem common_parameter_tip (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) :
    ∃! r, ParameterLands (direction a) r ∧ ParameterLands (direction b) r := by
  obtain ⟨y,hy,_⟩ := periodic_parameter_landing (Nat.succ_pos m) (period_of_return h.leftReturn)
  obtain ⟨z,hz,_⟩ := periodic_parameter_landing (Nat.succ_pos m) (period_of_return h.rightReturn)
  have he := parameter_tips_equal h hr hy hz
  exact ⟨y,⟨hy,he.symm ▸ hz⟩,fun _ hq => parameter_landing_unique hq.1 hy⟩

end LeanLibrary.CommonParameterTip
