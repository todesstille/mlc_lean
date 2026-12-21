module

public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Basin
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Suborbit
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Compact
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Subset
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Cover
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Distance
public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Post

public section
noncomputable section

namespace LeanLibrary.HyperbolicLanding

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

variable {p : ℕ} {c : ℂ}

theorem separated_of_attracting (hc : c ∈ locus p) : postSeparated c := by
  obtain ⟨x,ha⟩ := hc
  obtain ⟨hz,hx,hm,hf⟩ := basin_data ha
  obtain ⟨K,hk,hi,ho⟩ := compact_suborbit hz hx hm
  apply compact_to_separation (finite_cycle_covers ha.pos ho)
  apply separated_compacts (finite_cycle_compact (continuous_quadraticMap c) hk) (boundary_compact c)
  intro w hw hj
  rw [boundary_julia] at hj
  exact hj (hf (finite_cycle_subset hm hi hw))

theorem hyperbolic_trace (hc : c ∈ locus p) :
    ContinuousLanding c (seriesAt c) :=
  continuous_landing (chosen_chart (interior_subset (locus_interior p hc))) (separated_of_attracting hc)

theorem hyperbolic_access (hc : c ∈ locus p) {x : ℂ} (hx : quadraticMap c x = x)
    (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    ∃ u : ℂ, ∃ n : ℕ, 0 < n ∧ exactDirection n u ∧ landsAt c u x ∧
      allAccess (seriesAt c) x = angularOrbit n u :=
  repelling_access (hyperbolic_trace hc).chart (interior_subset (locus_interior p hc))
    (separated_of_attracting hc) hx hr

end LeanLibrary.HyperbolicLanding
