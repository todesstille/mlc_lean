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

theorem no_neutral_fixed {p : ℕ} {c x : ℂ} (hc : c ∈ locus p)
    (hm : minimalPeriod (quadraticMap c) x = 1) :
    ‖deriv (quadraticMap c) x‖ ≠ 1 := by
  -- BEGIN PROOF
  intro hunit
  have he : Realizes 1 c (deriv (quadraticMap c) x) :=
    ⟨x, hm, by simp only [LeanLibrary.HyperbolicComponents.value, Function.iterate_one]⟩
  exact (neutral_boundary Nat.one_pos hunit he).2 (locus_interior p hc)
  -- END PROOF

end LeanLibrary.DividingFixedPoint
