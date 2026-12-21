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

theorem combined_trace {c : ℂ} (hh : (∃ p : ℕ, c ∈ LeanLibrary.HyperbolicComponents.locus p) ∨
      ∃ (m : ℕ) (a : ℂ), UnitReturn c a m)
    (ht : ∀ (m : ℕ) (a : ℂ), UnitReturn c a m → ContinuousLanding c (seriesAt c)) :
    ContinuousLanding c (seriesAt c) := by
  -- BEGIN PROOF
  rcases hh with ⟨p, hp⟩ | ⟨m, a, hm⟩
  · exact hyperbolic_trace hp
  · exact ht m a hm
  -- END PROOF

end LeanLibrary.ParabolicLanding
