module

public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Defs

public section

namespace LeanLibrary.ChildRayPortrait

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

theorem access_equality {n : ℕ} {u c d x y : ℂ} (hc : c ∈ mandelbrotSet) (hd : d ∈ mandelbrotSet)
    (hn : 0 < n) (hu : periodicDirection n u)
    (hx : quadraticMap c x = x) (hy : quadraticMap d y = y) (ha : x ≠ 0) (hb : y ≠ 0)
    (hl : landsAt c u x) (hk : landsAt d u y) : fixedAccess c x = fixedAccess d y := by
  -- BEGIN PROOF
  exact (one_access_cycle hc (chosen_chart hc) hx ha hn hu hl).trans
    (one_access_cycle hd (chosen_chart hd) hy hb hn hu hk).symm
  -- END PROOF

end LeanLibrary.ChildRayPortrait
