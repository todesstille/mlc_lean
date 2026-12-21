module

public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Defs

public section

namespace LeanLibrary.MarkedRayTransport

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
open LeanLibrary.RootRaySpecialization
open LeanLibrary.SignedRayPortrait LeanLibrary.UnitFractionOrbit LeanLibrary.LiftedPortrait
open LeanLibrary.ChildRayPortrait
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteAttachment
open LeanLibrary.PrimaryComponent
open LeanLibrary.FiniteExceptions LeanLibrary.AnalyticLanding

theorem repelling_one_step {p : ℕ} {c x : ℂ} (hx : quadraticMap c x = x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) : 1 < ‖deriv (quadraticMap c) x‖ := by
  -- BEGIN PROOF
  rw [fixed_power hx rfl p, norm_pow] at hr
  by_contra hn
  exact (not_le_of_gt hr) (pow_le_one₀ (norm_nonneg _) (le_of_not_gt hn))
  -- END PROOF

end LeanLibrary.MarkedRayTransport
