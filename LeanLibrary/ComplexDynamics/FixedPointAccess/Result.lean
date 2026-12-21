module

public import LeanLibrary.ComplexDynamics.FixedPointAccess.AccessFiber
public import LeanLibrary.ComplexDynamics.FixedPointAccess.Compact
public import LeanLibrary.ComplexDynamics.FixedPointAccess.Nonempty
public import LeanLibrary.ComplexDynamics.FixedPointAccess.NoOpposite
public import LeanLibrary.ComplexDynamics.FixedPointAccess.Periodic
public import LeanLibrary.ComplexDynamics.FixedPointAccess.Repelling
public import LeanLibrary.ComplexDynamics.FixedPointAccess.Minimal

public section
noncomputable section

namespace LeanLibrary.FixedPointAccess

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait
open LeanLibrary.PeriodicFiber
open LeanLibrary.FullPrimaryPortrait LeanLibrary.SemicircleLift LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod

variable {g : ℂ → ℂ} {c x : ℂ}

theorem fixed_access (h : ContinuousLanding c g) (hc : c ∈ mandelbrotSet)
    (hx : quadraticMap c x = x) (hj : x ∈ juliaBoundary c) (hn : x ≠ 0) :
    ∃ u : ℂ, ∃ p : ℕ, 0 < p ∧ exactDirection p u ∧ Lands g u x ∧
      allAccess g x = angularOrbit p u := by
  obtain ⟨u,hu⟩ := access_nonempty h hj
  have hm := access_forward hc h.chart hx
  obtain ⟨p,hp,he⟩ := least_ray_period
    (periodic_fiber (access_compact h (access_fiber h x)) (no_opposite_access h.chart hn) hm u hu)
  exact ⟨u,p,hp,he,hu.2,one_access_cycle hc h.chart hx hn hp he.1 hu.2⟩

theorem repelling_access (h : ExteriorChart c g) (hc : c ∈ mandelbrotSet) (hs : postSeparated c)
    (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    ∃ u : ℂ, ∃ p : ℕ, 0 < p ∧ exactDirection p u ∧ Lands g u x ∧
      allAccess g x = angularOrbit p u :=
  fixed_access (continuous_landing h hs) hc hx (repelling_fixed hx hr).1 (repelling_fixed hx hr).2

end LeanLibrary.FixedPointAccess
