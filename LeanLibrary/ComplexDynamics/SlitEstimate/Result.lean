module

public import LeanLibrary.ComplexDynamics.SlitEstimate.Formula
public import LeanLibrary.ComplexDynamics.SlitEstimate.Error
public import LeanLibrary.ComplexDynamics.SlitEstimate.Limit
public import LeanLibrary.ComplexDynamics.SlitEstimate.Tube
public import LeanLibrary.ComplexDynamics.SlitEstimate.Translate
public import LeanLibrary.ComplexDynamics.SlitEstimate.Axis
public import LeanLibrary.ComplexDynamics.SlitEstimate.Sign

public section
noncomputable section

namespace LeanLibrary.SlitEstimate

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

variable {A : Set ℂ} {u w : ℂ}

theorem eventual_slit_ray (h : FiniteCuts A) (hu : u ∈ A) (hw : ‖w‖ = 1) (hn : w ∉ A) :
    ∀ᶠ H in atTop, ∀ t : ℝ, 0 < t → squareRemainder (parameterRay w H) u t ∈ slitPlane := by
  have hm := h.system.1 u hu
  have hs := root_target hw hm (fun he => hn (he ▸ h.system.2 hu))
  apply remainder_slit (F := fun H t => squareRemainder (parameterRay w H) u t) hs (far_margin_zero hw)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  intro t ht
  have hc := ray_free h hw hn hH
  exact remainder_norm hm (remainder_identity (full_data h.system hc hu ht).2.2.2)
    (main_error_bound h hc (h.system.2 hu) (by linarith))

theorem eventual_positive (h : FiniteCuts A) (hu : u ∈ A) (hw : ‖w‖ = 1) (hn : w ∉ A) :
    ∀ᶠ H in atTop, ∀ t : ℝ, 0 < t → 0 < (u * fullRay (parameterRay w H) u t).re := by
  filter_upwards [eventual_slit_ray h hu hw hn,eventually_gt_atTop (0:ℝ)] with H hh ht
  have hc := ray_free h hw hn ht
  apply continuous_sign (f := fun t => (u * fullRay (parameterRay w H) u t).re)
  · exact continuous_re.comp_continuousOn (continuousOn_const.mul (full_continuous h.system hc hu))
  · exact fun t hp => slit_real_nonzero (square_slit (hh t hp))
  · exact positive_start h hc hu

end LeanLibrary.SlitEstimate
