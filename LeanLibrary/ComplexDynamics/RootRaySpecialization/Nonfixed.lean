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

theorem repelling_nonfixed {c x u : ℂ} {n : ℕ} (hc : c ∈ closure mainCardioid)
    (hn : 0 < n) (hu : periodicDirection n u) (hv : periodicDirection n (u^2))
    (hne : u ≠ u^2) (hl : landsAt c u x) (hr : 1 < ‖deriv ((quadraticMap c)^[n]) x‖) :
    quadraticMap c x ≠ x := by
  -- BEGIN PROOF
  intro hx
  have hl' : landsAt c (u ^ 2) x := by
    simpa only [squareIter, pow_one, iterate_one, hx] using
      lands_forward (cardioid_limit hc).1 hu.1 hl 1 (scale_tendsto 1)
  have he := pair_on_boundary hc hn hu hv hne hl hl'
  rw [he, norm_one] at hr
  exact (lt_irrefl 1) hr
  -- END PROOF

end LeanLibrary.RootRaySpecialization
