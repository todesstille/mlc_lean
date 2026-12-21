module

public import LeanLibrary.ComplexDynamics.PeriodicFiber.Limit
public import LeanLibrary.ComplexDynamics.PeriodicFiber.Commutation
public import LeanLibrary.ComplexDynamics.PeriodicFiber.LimitGap
public import LeanLibrary.ComplexDynamics.PeriodicFiber.Impossible
public import LeanLibrary.ComplexDynamics.PeriodicFiber.Repeat
public import LeanLibrary.ComplexDynamics.PeriodicFiber.Strip

public section
noncomputable section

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

variable {S : Set ℂ} {u : ℂ}

theorem compact_period (hk : IsCompact S) (hn : ∀ z ∈ S, ‖z‖ = 1)
    (ha : ∀ a ∈ S, ∀ b ∈ S, a ≠ -b)
    (hm : MapsTo (fun z : ℂ => z^2) S S) (hu : u ∈ S) :
    ∃ k : ℕ, 0 < k ∧ squareIter k u = u := by
  obtain ⟨δ,hd,hδ⟩ := separate_pairs hk hn ha hm
  obtain ⟨w,hw,s,hs,ht⟩ := square_cluster hk hm hu
  have hi : ¬ Injective (fun i : ℕ => squareIter i u) := by
    intro hi
    apply no_infinite_gap hk (a := fun i => squareIter i w) (invariant_iterate hm hw) hd
    intro i j hij
    exact limit_gap hs (commuted_limit ht i) (commuted_limit ht j)
      (hδ _ (invariant_iterate hm hu i) _ (invariant_iterate hm hu j) (hi.ne hij))
  obtain ⟨m,k,hk',he⟩ := square_repeat hi
  exact ⟨k,hk',fiber_strip hm ha hu he⟩

end LeanLibrary.PeriodicFiber
