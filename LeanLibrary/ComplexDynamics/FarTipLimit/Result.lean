module

public import LeanLibrary.ComplexDynamics.FarTipLimit.Sign
public import LeanLibrary.ComplexDynamics.FarTipLimit.Height
public import LeanLibrary.ComplexDynamics.FarTipLimit.Square
public import LeanLibrary.ComplexDynamics.FarTipLimit.Limit
public import LeanLibrary.ComplexDynamics.FarTipLimit.Sum
public import LeanLibrary.ComplexDynamics.FarTipLimit.Select

public section
noncomputable section

namespace LeanLibrary.FarTipLimit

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

theorem far_tip_limit {A : Set ℂ} {u w : ℂ} (h : FiniteCuts A) (hu : u ∈ A)
    (hw : ‖w‖ = 1) (hn : w ∉ A) :
    Tendsto (fun H => scaledTip (parameterRay w H) u) atTop (𝓝 (angularRoot w u)) := by
  have hm := h.system.1 u hu
  have hs := root_target hw hm (fun he => hn (he ▸ h.system.2 hu))
  apply root_limit (angular_root_positive hm hs)
  · rw [angular_root_sq hw hm]
    apply square_tends (far_radius_limit hw) (far_parameter_limit hw)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
    have hc := ray_free h hw hn hH
    exact scaled_tip_bound (tip_step h hu hc double_tends) (tip_ground h hc (h.system.2 hu))
  · filter_upwards [eventual_positive h hu hw hn,eventually_gt_atTop (0:ℝ)] with H hp hH
    exact root_sum_lower hm (tip_nonnegative (full_lands h hu (ray_free h hw hn hH)) hp)

end LeanLibrary.FarTipLimit
