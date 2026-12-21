module

public import LeanLibrary.ComplexDynamics.WindowLogarithm.Defs

public section

namespace LeanLibrary.WindowLogarithm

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

theorem log_difference {a b : ℝ} {f g : ℝ → ℂ} (ha : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t ∈ Icc a b, Complex.exp (f t) = Complex.exp (g t)) :
    f b - f a = g b - g a := by
  -- BEGIN PROOF
  have h₁ (t : ℝ) (ht : t ∈ Icc a b) : Complex.exp ((f - g) t) = 1 := by
    rw [Pi.sub_apply, Complex.exp_sub, he t ht, div_self (Complex.exp_ne_zero _)]
  have heq := Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Icc
    (hf.sub hg).continuousOn
    (fun s hs t ht => Subtype.ext ((h₁ s hs).trans (h₁ t ht).symm))
    (right_mem_Icc.mpr ha) (left_mem_Icc.mpr ha)
  change f b - g b = f a - g a at heq
  linear_combination heq
  -- END PROOF

end LeanLibrary.WindowLogarithm
