module

public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Scale
public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Tip
public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Direction
public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Orbit
public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Boundary
public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Analytic

public section
noncomputable section

namespace LeanLibrary.FreePeriodicReturn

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

variable {A : Set ℂ} {c u : ℂ} {p : ℕ}

theorem free_tip_iterate (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A) (n : ℕ) :
    (quadraticMap c)^[n] (freeTip c u) = freeTip c (squareIter n u) :=
  tip_iteration (angle_iterate h.system hu) (fun _ hw => tip_step h hw hc double_tends) n

theorem free_periodic (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A)
    (he : squareIter p u = u) : IsPeriodicPt (quadraticMap c) p (freeTip c u) := by
  change (quadraticMap c)^[p] (freeTip c u) = freeTip c u
  rw [free_tip_iterate h hu hc,he]

theorem free_julia (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A) :
    freeTip c u ∈ Dynamics.juliaSet (quadraticMap c) :=
  full_boundary (full_lands h hu hc) (fun _ ht => (full_data h.system hc hu ht).1)

theorem free_multiplier_lower (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A)
    (hp : 0 < p) (he : squareIter p u = u) :
    1 ≤ ‖deriv ((quadraticMap c)^[p]) (freeTip c u)‖ :=
  neutral_or_repelling hp (free_periodic h hu hc he) (free_julia h hu hc)

end LeanLibrary.FreePeriodicReturn
