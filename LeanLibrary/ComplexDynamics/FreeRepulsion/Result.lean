module

public import LeanLibrary.ComplexDynamics.FreeRepulsion.Point
public import LeanLibrary.ComplexDynamics.FreeRepulsion.Product
public import LeanLibrary.ComplexDynamics.FreeRepulsion.Shrink
public import LeanLibrary.ComplexDynamics.FreeRepulsion.Minimum
public import LeanLibrary.ComplexDynamics.FreeRepulsion.Exclude
public import LeanLibrary.ComplexDynamics.FreeRepulsion.Iterate

public section
noncomputable section

namespace LeanLibrary.FreeRepulsion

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

variable {A : Set ℂ} {c u : ℂ} {p : ℕ}

theorem free_repelling (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A)
    (hp : 0 < p) (he : squareIter p u = u) :
    1 < ‖deriv ((quadraticMap c)^[p]) (freeTip c u)‖ := by
  have ha : AnalyticOnNhd ℂ (freeMultiplier p u) (freeParameters A) :=
    fun d hd => branch_multiplier (f := fun b => freeTip b u) (free_analytic h hu d hd) p
  have hl : ∀ d ∈ freeParameters A, 1 ≤ ‖freeMultiplier p u d‖ :=
    fun _ hd => free_multiplier_lower h hu hd hp he
  have hf : ∀ d ∈ freeParameters A, d ∈ farSet → 1 < ‖freeMultiplier p u d‖ :=
    fun _ hd hn => expanded_derivative (far_tip_orbit h hu hd hn
      (fun _ hx => far_julia_large hn hx)) hp
  rcases (hl c hc).eq_or_lt with hn | hr
  · have hm := strict_minimum (U := freeParameters A) isOpen_interior hc (ha c hc) hl
      hn.symm (fun _ hv => smaller_near hn.symm hv)
    exact (nonconstant_minimum h hc ha hf hn.symm hm).elim
  · exact hr

end LeanLibrary.FreeRepulsion
