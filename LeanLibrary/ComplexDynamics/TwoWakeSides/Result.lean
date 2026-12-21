module

public import LeanLibrary.ComplexDynamics.TwoWakeSides.WindowPath
public import LeanLibrary.ComplexDynamics.TwoWakeSides.Outside
public import LeanLibrary.ComplexDynamics.TwoWakeSides.Split
public import LeanLibrary.ComplexDynamics.TwoWakeSides.Separated
public import LeanLibrary.ComplexDynamics.TwoWakeSides.Sides

public section
noncomputable section

namespace LeanLibrary.TwoWakeSides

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

variable {a b : ℝ} {m : ℕ} {c x r : ℂ} {g : ℂ → ℂ}

theorem wake_sides (h : CharacteristicGap c g x a b m)
    (hr : c ∉ rayTips (gapAngles a b m)) (ha : ParameterLands (direction a) r)
    (hb : ParameterLands (direction b) r) :
    (wakeBoundary a b r)ᶜ = openWake a b r ∪ otherWake a b r ∧
    Disjoint (openWake a b r) (otherWake a b r) ∧
    (openWake a b r).Nonempty ∧ (otherWake a b r).Nonempty := by
  have he := wake_identification h hr ha hb
  have hi : parameterWindow a b ⊆ openWake a b r := he.symm ▸ whole_window h hr
  have hj : parameterWindow b (a+1) ⊆ otherWake a b r :=
    window_in_piece h.upper (second_avoids h.lower h.upper (tip_member (direction_norm _) ha))
  have hs : ∀ t, levelLoop t ∈ openWake a b r ↔ direction t ∈ gapArc a b := by
    rw [he]
    exact loop_sector (fun _ hd => exterior_window_iff h hr hd)
  exact ⟨component_split hi hj (fun _ hd => each_piece_meets_arc ha hb hd),
    separate_anchors h.upper hs, sides_nonempty h.lower h.upper hi hj⟩

end LeanLibrary.TwoWakeSides
