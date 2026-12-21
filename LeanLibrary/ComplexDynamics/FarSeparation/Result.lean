module

public import LeanLibrary.ComplexDynamics.FarSeparation.Height
public import LeanLibrary.ComplexDynamics.FarSeparation.Lower
public import LeanLibrary.ComplexDynamics.FarSeparation.Product
public import LeanLibrary.ComplexDynamics.FarSeparation.Barrier
public import LeanLibrary.ComplexDynamics.FarSeparation.Connected
public import LeanLibrary.ComplexDynamics.FarSeparation.Inverse

public section
noncomputable section

namespace LeanLibrary.FarSeparation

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

theorem low_contraction {A : Set ℂ} {c u : ℂ} {s t : ℝ} (hs : angularSystem A)
    (hc : c ∈ freeParameters A) (hu : u ∈ A) (hd : c ∈ farSet)
    (ha : s ∈ lowTimes c) (hb : t ∈ lowTimes c) :
    ‖fullRay c u s - fullRay c u t‖ ≤
      (1/2)*‖quadraticMap c (fullRay c u s) - quadraticMap c (fullRay c u t)‖ := by
  have hf : ContinuousOn (fullRay c u) (lowTimes c) :=
    (full_continuous hs hc hu).mono (fun _ hx => hx.1)
  have hz := low_bound hs hc hu ha
  have hl := first_lower hd hz
  apply contract_on_branch hd
  exact same_branch (S := lowTimes c) isPreconnected_Ioo hf ha hb hl
    (fun _ hx => no_half_sum (basin_range c).1 hl (small_product hd hz (low_bound hs hc hu hx)))

end LeanLibrary.FarSeparation
