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

theorem separated_compacts {K J : Set ℂ} (hk : IsCompact K) (hj : IsCompact J) (hn : ∀ x ∈ K, x ∉ J) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ y ∈ J, x ∉ ball y R := by
  -- BEGIN PROOF
  have hd : Continuous (fun z : ℂ × ℂ => dist z.1 z.2) :=
    continuous_fst.dist continuous_snd
  have hp : ∀ z ∈ K ×ˢ J, 0 < dist z.1 z.2 := by
    intro z hz
    exact dist_pos.mpr fun he => hn z.1 hz.1 (he.symm ▸ hz.2)
  obtain ⟨R, hR, hmin⟩ := (hk.prod hj).exists_forall_le' hd.continuousOn hp
  refine ⟨R, hR, ?_⟩
  intro x hx y hy hball
  exact (not_lt_of_ge (hmin (x, y) ⟨hx, hy⟩)) (mem_ball.mp hball)
  -- END PROOF

end LeanLibrary.HyperbolicLanding
