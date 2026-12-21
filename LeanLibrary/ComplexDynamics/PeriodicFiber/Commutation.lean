module

public import LeanLibrary.ComplexDynamics.PeriodicFiber.Defs

public section

namespace LeanLibrary.PeriodicFiber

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

theorem commuted_limit {s : ℕ → ℕ} {u w : ℂ} (ht : Tendsto (fun n => squareIter (s n) u) atTop (𝓝 w))
    (i : ℕ) :
    Tendsto (fun n => squareIter (s n) (squareIter i u)) atTop (𝓝 (squareIter i w)) := by
  -- BEGIN PROOF
  have hi : Tendsto (fun n => squareIter i (squareIter (s n) u)) atTop (𝓝 (squareIter i w)) :=
    ht.pow ((2 : ℕ)^i)
  exact hi.congr (fun n => iterates_commute i (s n) u)
  -- END PROOF

end LeanLibrary.PeriodicFiber
