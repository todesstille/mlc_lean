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

theorem square_cluster {S : Set ℂ} (hk : IsCompact S) (hm : MapsTo (fun z : ℂ => z^2) S S)
    {u : ℂ} (hu : u ∈ S) :
    ∃ w ∈ S, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => squareIter (s n) u) atTop (𝓝 w) := by
  -- BEGIN PROOF
  exact hk.tendsto_subseq (fun i => invariant_iterate hm hu i)
  -- END PROOF

end LeanLibrary.PeriodicFiber
