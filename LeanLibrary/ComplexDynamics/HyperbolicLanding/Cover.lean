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

theorem finite_cycle_covers {f : ℂ → ℂ} {p : ℕ} {z : ℂ} {K : Set ℂ} (hp : 0 < p)
    (hk : ∀ n : ℕ, (f^[p])^[n] z ∈ K) (m : ℕ) : f^[m] z ∈ cycleCompact f p K := by
  -- BEGIN PROOF
  unfold cycleCompact
  refine mem_iUnion.mpr ⟨m % p, mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hp), ?_⟩⟩
  refine ⟨(f^[p])^[m / p] z, hk (m / p), ?_⟩
  rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
  -- END PROOF

end LeanLibrary.HyperbolicLanding
