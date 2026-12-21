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

theorem basin_data {p : ℕ} {c x : ℂ} (ha : Attracts p c x) :
    let A := Dynamics.cycleAttractingBasin (quadraticMap c) p x
    c ∈ A ∧ x ∈ A ∧ MapsTo (quadraticMap c) A A ∧ A ⊆ Dynamics.fatouSet (quadraticMap c) := by
  -- BEGIN PROOF
  have hattr := paper_attracting ha
  obtain ⟨hp, hfix⟩ := Dynamics.isAttractingPeriodicPt_iff.mp hattr
  have hm := Dynamics.mapsTo_cycleAttractingBasin hp hfix.isFixedPt (continuous_quadraticMap c)
  have hc := hm (zero_mem_cycleAttractingBasin_quadraticMap hattr)
  rw [quadraticMap_zero_right] at hc
  exact ⟨hc, Dynamics.mem_cycleAttractingBasin_of_isPeriodicPt hp hfix.isFixedPt, hm,
    Dynamics.IsAttractingPeriodicPt.cycleAttractingBasin_subset_fatouSet
      (differentiable_quadraticMap c) hattr⟩
  -- END PROOF

end LeanLibrary.HyperbolicLanding
