module

public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Nonzero
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Tip
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Inner
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Separate
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Algebra
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Axes
public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Directions

public section
noncomputable section

namespace LeanLibrary.KernelNonvanishing

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel

variable {g : ℂ → ℂ} {c u v x y : ℂ}

theorem distinct_values (h : RayEnd c g u x) (k : RayEnd c g v y) (hxy : x ≠ y)
    {s t : unitInterval} (hs : s ≠ 0) (ht : t ≠ 0) :
    closedValue g u x s ≠ closedValue g v y t :=
  value_separation h k (different_directions h k hxy) hxy (value_end h) (value_end k)
    hs ht (fun hn => value_inner h hn (radius_nonzero h.unit hs))
    (fun hn => value_inner k hn (radius_nonzero k.unit ht))

theorem kernel_nonzero (h : RayEnd c g u x) (k : RayEnd c g v y) (hxy : x ≠ y) :
    ∀ p, rayKernel g u v x y p ≠ 0 := by
  rintro ⟨s,t⟩
  by_cases hs : s = 0
  · rw [hs,(ray_axes h k).1]
    exact one_ne_zero
  by_cases ht : t = 0
  · rw [ht,(ray_axes h k).2]
    exact one_ne_zero
  have hn : radiusArg v t ≠ radiusArg u s := fun he =>
    hs (radius_distinct h.unit k.unit (different_directions h k hxy) he).1
  exact kernel_nonzero_of_values (radius_nonzero h.unit hs) (radius_nonzero k.unit ht)
    hn (distinct_values h k hxy hs ht)

end LeanLibrary.KernelNonvanishing
