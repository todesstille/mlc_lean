module

public import LeanLibrary.ComplexDynamics.RootRaySpecialization.Defs

public section

namespace LeanLibrary.RootRaySpecialization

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
open LeanLibrary.DividingFixedPoint
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicLanding LeanLibrary.PeriodicDirections LeanLibrary.ParabolicAccess

theorem neutral_at_root {c a x : ℂ} {n : ℕ} (ha : quadraticMap c a = a)
    (hd : ‖deriv (quadraticMap c) a‖ = 1) (hn : 0 < n)
    (hx : IsPeriodicPt (quadraticMap c) n x)
    (he : deriv ((quadraticMap c)^[n]) x = 1) : x = a := by
  -- BEGIN PROOF
  have hx' : NeutralReturn n c x := by
    refine ⟨hn, hx, ?_⟩
    change ‖deriv ((quadraticMap c)^[n]) x‖ = 1
    rw [he, norm_one]
  have ha' : NeutralReturn 1 c a := by
    refine ⟨by decide, by simpa only [iterate_one] using ha, ?_⟩
    change ‖deriv ((quadraticMap c)^[1]) a‖ = 1
    simpa only [iterate_one] using hd
  obtain ⟨j, hj, hjx⟩ := same_neutral_orbit hx' ha'
  have hj₀ : j = 0 := by omega
  simpa only [hj₀, iterate_zero_apply] using hjx
  -- END PROOF

end LeanLibrary.RootRaySpecialization
