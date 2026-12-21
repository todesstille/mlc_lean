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

theorem fixed_periodic_access {c x : ℂ} (hc : c ∈ mandelbrotSet) (ht : ContinuousLanding c (seriesAt c))
    (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    ∃ u : ℂ, ∃ n : ℕ, 0 < n ∧ exactDirection n u ∧ landsAt c u x ∧
      allAccess (seriesAt c) x = angularOrbit n u := by
  -- BEGIN PROOF
  obtain ⟨hj, hn⟩ := repelling_fixed hx hr
  exact fixed_access ht hc hx hj hn
  -- END PROOF

end LeanLibrary.ParabolicLanding
