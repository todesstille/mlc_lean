module

public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Cardioid
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Multiplier
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Divisor
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Exact
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Scale
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Forward
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Distinct
public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Norm

public section
noncomputable section

namespace LeanLibrary.PrimaryRayPeriod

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

variable {p : ℕ} {c b u a : ℂ}

theorem exact_at_primitive (hc : c ∈ mandelbrotSet) (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (ha : quadraticMap c a = a) (hd : deriv (quadraticMap c) a = b)
    (hu : periodicDirection p u) (hl : landsAt c u a) :
    exactDirection p u :=
  no_early_return hu (fun k hk hv =>
    return_divisible hc hb (primitive_norm hp hb) hv hk (fixed_power ha hd k) hl)

theorem primary_ray_cycle (hp : 0 < p) (hb : IsPrimitiveRoot b p) :
    ∃ u : ℂ, exactDirection p u ∧ InjOn (fun i => squareIter i u) (Iio p) ∧
      ∀ i : ℕ, landsAt (cardioidParam b) (squareIter i u) (b/2) := by
  have hc := cardioid_boundary (primitive_norm hp hb) cardioid_image
  have hm := (cardioid_limit hc).1
  obtain ⟨ha,hd⟩ := cardioid_fixed b
  obtain ⟨v,hv,hl⟩ := parabolic_access hc hp ha ((fixed_power ha hd p).trans hb.pow_eq_one)
  have he := exact_at_primitive hm hp hb ha hd hv hl
  refine ⟨v,he,cycle_injective he,?_⟩
  intro i
  have hi := lands_forward hm hv.1 hl i (scale_tendsto i)
  have hf : (quadraticMap (cardioidParam b))^[i] (b/2) = b/2 := fixed_iterate ha i
  rwa [hf] at hi

end LeanLibrary.PrimaryRayPeriod
