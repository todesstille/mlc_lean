module

public import LeanLibrary.ComplexDynamics.HighRayError.Disk
public import LeanLibrary.ComplexDynamics.HighRayError.Pole
public import LeanLibrary.ComplexDynamics.HighRayError.Radius
public import LeanLibrary.ComplexDynamics.HighRayError.Estimate
public import LeanLibrary.ComplexDynamics.HighRayError.Below
public import LeanLibrary.ComplexDynamics.HighRayError.Positive

public section
noncomputable section

namespace LeanLibrary.HighRayError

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

variable {A : Set ℂ} {c u : ℂ} {t : ℝ}

theorem main_error_bound (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (hu : u ∈ A) (ht : 0 < t) : basinRadius c * ‖mainError c u t‖ ≤ 160 := by
  obtain ⟨hh,_,he,_⟩ := full_data h.system hc hu ht
  have hn := h.system.1 u hu
  rcases le_or_gt t (potential c 0) with hl | hl
  · exact low_error hn hl hh
  · exact high_error (he hl) (upper_main hn) (whole_disk_error (upper_input hn hl).1) (input_size hn)

theorem positive_start (h : FiniteCuts A) (hc : c ∈ freeParameters A)
    (hu : u ∈ A) : ∃ t : ℝ, 0 < t ∧ 0 < (u * fullRay c u t).re := by
  obtain ⟨t,ht'⟩ := exists_gt (max 0 (potential c 0 + Real.log 32))
  obtain ⟨ht,hl⟩ := max_lt_iff.mp ht'
  have hn := h.system.1 u hu
  obtain ⟨hh,hd⟩ := deep_inputs hn hl
  exact ⟨t,ht,deep_real_positive hd ((full_data h.system hc hu ht).2.2.1 hh) (upper_main hn)⟩

end LeanLibrary.HighRayError
