module

public import LeanLibrary.ComplexDynamics.CommonParameterTip.Defs

public section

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

theorem loop_flat {a b : ℝ} {W : Set ℂ} {ρ : ℂ → ℝ} {L : ℂ → ℂ}
    (hb : b < a+1) (hc : Continuous levelLoop) (hp : levelLoop (a+1) = levelLoop a)
    (hl : Continuous L) (he : ∀ z, Complex.exp (L z) = patchedTurn W ρ z)
    (hi : ∀ t ∈ Icc b (a+1), patchedTurn W ρ (levelLoop t) = 1) :
    L (levelLoop b) = L (levelLoop a) := by
  -- BEGIN PROOF
  have hd := log_constant hb.le (hl.comp hc) (fun t ht => (he (levelLoop t)).trans (hi t ht))
  change L (levelLoop (a + 1)) = L (levelLoop b) at hd
  rw [hp] at hd
  exact hd.symm
  -- END PROOF

end LeanLibrary.CommonParameterTip
