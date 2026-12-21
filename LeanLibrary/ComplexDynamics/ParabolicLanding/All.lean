module

public import LeanLibrary.ComplexDynamics.ParabolicLanding.Defs

public section

namespace LeanLibrary.ParabolicLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.ParabolicTails
open LeanLibrary.BoundaryParametrization LeanLibrary.QuadraticRigidity LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParabolicRoots LeanLibrary.FixedRayCycle LeanLibrary.HyperbolicLanding

theorem all_periods {c x : ℂ} {g : ℂ → ℂ} (h : ContinuousLanding c g)
    (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x) (hn : x ≠ 0)
    (hj : x ∈ juliaBoundary c) :
    (allAccess g x).Finite ∧ (allAccess g x).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨u, p, hp, _, _, he⟩ := fixed_access h hc hx hj hn
  rw [he]
  exact ⟨orbit_finite p u, ⟨u, orbit_start u hp⟩⟩
  -- END PROOF

end LeanLibrary.ParabolicLanding
