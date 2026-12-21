module

public import LeanLibrary.ComplexDynamics.HyperbolicLanding.Defs

public section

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

theorem compact_to_separation {K : Set ℂ} {c : ℂ} (ho : ∀ n : ℕ, (quadraticMap c)^[n] c ∈ K)
    (hd : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ y ∈ juliaBoundary c, x ∉ ball y R) :
    postSeparated c := by
  -- BEGIN PROOF
  obtain ⟨R, hR, h⟩ := hd
  exact ⟨R, hR, fun y hy n => h _ (ho n) y hy⟩
  -- END PROOF

end LeanLibrary.HyperbolicLanding
