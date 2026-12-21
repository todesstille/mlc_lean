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

theorem finite_cycle_subset {f : ℂ → ℂ} {p : ℕ} {K A : Set ℂ} (hm : MapsTo f A A) (hi : K ⊆ A) :
    cycleCompact f p K ⊆ A := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨i, hzUnion⟩ := mem_iUnion.mp hz
  obtain ⟨_, hzImage⟩ := mem_iUnion.mp hzUnion
  obtain ⟨w, hw, rfl⟩ := hzImage
  exact hm.iterate i (hi hw)
  -- END PROOF

end LeanLibrary.HyperbolicLanding
