module

public import LeanLibrary.ComplexDynamics.OutsideGap.Product
public import LeanLibrary.ComplexDynamics.OutsideGap.Ratio
public import LeanLibrary.ComplexDynamics.OutsideGap.Real
public import LeanLibrary.ComplexDynamics.OutsideGap.Candidate
public import LeanLibrary.ComplexDynamics.OutsideGap.Positive
public import LeanLibrary.ComplexDynamics.OutsideGap.Negative
public import LeanLibrary.ComplexDynamics.OutsideGap.Opposite

public section
noncomputable section

namespace LeanLibrary.OutsideGap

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

theorem excluded_direction {c x : ℂ} {g : ℂ → ℂ} {a b t : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) (hb : b < t) (ht : t < a+1)
    (hn : direction a ≠ direction t) (hk : direction b ≠ direction t) :
    ¬ sameItinerary (direction t) (direction a) (direction b) := by
  intro hi
  obtain ⟨hl,hr⟩ := last_doubling h
  rw [angle_double] at hl hr
  have he := hi m
  rw [← angle_power,← angle_power] at he
  have hp := angular_root_positive (direction_norm (angleAfter m a))
    (root_target (direction_norm t) (direction_norm _) (by rw [hl]; exact hn : direction (angleAfter m a)^2 ≠ direction t))
  have hq := angular_root_positive (direction_norm (angleAfter m b))
    (root_target (direction_norm t) (direction_norm _) (by rw [hr]; exact hk : direction (angleAfter m b)^2 ≠ direction t))
  rw [← he] at hq
  exact opposite_roots ((witness_square hl (angle_ratio a t)).trans
    (angular_root_sq (direction_norm t) (direction_norm (angleAfter m a))).symm)
    (left_sign (direction_norm _) (h.lower.trans hb) ht sign_formula)
    (right_sign h.lower hb ht (last_gap h).1.2.2 angle_product sign_formula) hp hq

end LeanLibrary.OutsideGap
