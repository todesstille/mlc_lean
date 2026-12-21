module

public import LeanLibrary.ComplexDynamics.DividingFixedPoint.Defs

public section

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

theorem no_attracting_fixed {p : ℕ} {c x : ℂ} (hp : 1 < p) (hc : c ∈ locus p)
    (hx : quadraticMap c x = x) (hm : minimalPeriod (quadraticMap c) x = 1) :
    ¬ ‖deriv (quadraticMap c) x‖ < 1 := by
  -- BEGIN PROOF
  intro hlt
  obtain ⟨w, hw⟩ := hc
  have ha : Dynamics.IsAttractingPeriodicPt (quadraticMap c) 1 x :=
    ⟨by decide, (show IsFixedPt (quadraticMap c) x from hx).iterate 1,
      (differentiable_quadraticMap c).iterate 1 x, by simpa only [iterate_one] using hlt⟩
  obtain ⟨j, hj, he⟩ := eq_iterate_of_isAttractingPeriodicPt_quadraticMap ha (paper_attracting hw)
  have hj₀ : j = 0 := by omega
  rw [hj₀, iterate_zero_apply] at he
  have hp' := hw.period
  rw [he, hm] at hp'
  exact (not_le_of_gt hp) (le_of_eq hp'.symm)
  -- END PROOF

end LeanLibrary.DividingFixedPoint
