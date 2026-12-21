module

public import LeanLibrary.ComplexDynamics.DividingFixedPoint.One
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.NoAttractor
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.NoNeutral
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.OneRay
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.ZeroAngle
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.Other
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.Companion
public import LeanLibrary.ComplexDynamics.DividingFixedPoint.Different

public section
noncomputable section

namespace LeanLibrary.DividingFixedPoint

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
open LeanLibrary.FixedPointAccess
open LeanLibrary.HyperbolicComponents LeanLibrary.CanonicalRays
open LeanLibrary.RayPersistence
open LeanLibrary.HyperbolicLanding
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ConstantPortrait

variable {p : ℕ} {c x : ℂ}

theorem fixed_repels (hp : 1 < p) (hc : c ∈ locus p) (hx : quadraticMap c x = x) :
    1 < ‖deriv (quadraticMap c) x‖ := by
  have hm := fixed_minimal hx
  exact lt_of_le_of_ne (le_of_not_gt (no_attracting_fixed hp hc hx hm))
    (no_neutral_fixed hc hm).symm

theorem has_fixed_pair (hp : 1 < p) (hc : c ∈ locus p) :
    ∃ u : ℂ, ∃ n : ℕ, 0 < n ∧ exactDirection n u ∧ u ≠ u^2 ∧ fixedPair c u := by
  have hm := interior_subset (locus_interior p hc)
  obtain ⟨x,hx,hf⟩ := zero_angle_fixed hm one_direction.1
  obtain ⟨hy,hn⟩ := other_fixed hf (fixed_repels hp hc hf)
  obtain ⟨u,n,hp',he,hl,_⟩ := hyperbolic_access hc hy (fixed_repels hp hc hy)
  exact ⟨u,n,hp',he,not_one_ray hx hl hn he.1.1 one_direction.2,
    pair_from_ray hm hy he.1.1 hl⟩

end LeanLibrary.DividingFixedPoint
