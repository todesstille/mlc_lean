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

theorem compact_suborbit {f : ℂ → ℂ} {p : ℕ} {z x : ℂ}
    (hz : z ∈ Dynamics.cycleAttractingBasin f p x) (hx : x ∈ Dynamics.cycleAttractingBasin f p x)
    (hm : MapsTo f (Dynamics.cycleAttractingBasin f p x) (Dynamics.cycleAttractingBasin f p x)) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Dynamics.cycleAttractingBasin f p x ∧
      ∀ n : ℕ, (f^[p])^[n] z ∈ K := by
  -- BEGIN PROOF
  obtain ⟨j, _, hj⟩ := Dynamics.mem_cycleAttractingBasin_iff.mp hz
  have ht := Dynamics.mem_attractingBasin_iff.mp hj
  refine ⟨_, ht.isCompact_insert_range, ?_, fun n => mem_insert_of_mem _ (mem_range_self n)⟩
  intro y hy
  rcases mem_insert_iff.mp hy with rfl | hy'
  · exact hm.iterate j hx
  · obtain ⟨n, rfl⟩ := hy'
    exact (hm.iterate p).iterate n hz
  -- END PROOF

end LeanLibrary.HyperbolicLanding
