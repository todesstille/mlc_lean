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

theorem fiber_strip {S : Set ℂ} (hm : MapsTo (fun z : ℂ => z^2) S S)
    (ha : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b) {u : ℂ} (hu : u ∈ S)
    {m k : ℕ} (he : squareIter m u = squareIter (m+k) u) :
    squareIter k u = u := by
  -- BEGIN PROOF
  refine strip_preperiod ?_ he
  intro i j hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · exact (ha _ (invariant_iterate hm hu i) _ (invariant_iterate hm hu j) hneg).elim
  -- END PROOF

end LeanLibrary.PeriodicFiber
