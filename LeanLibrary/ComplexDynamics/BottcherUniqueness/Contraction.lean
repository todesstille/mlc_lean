module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Defs

public section

namespace LeanLibrary.BottcherUniqueness

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding

theorem series_decay {f g : ℂ → ℂ} (h0 : ∀ z ∈ seedDisk, ‖f z - g z‖ ≤ neighborBound 0)
    (hs : ∀ z ∈ seedDisk, 3/2 ≤ ‖f z + g z‖)
    (he : ∀ z ∈ seedDisk, (f z - g z)*(f z + g z) = f (z^2) - g (z^2)) :
    ∀ n : ℕ, ∀ z ∈ seedDisk, ‖f z - g z‖ ≤ neighborBound n := by
  -- BEGIN PROOF
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro z hz
    exact neighbor_decay (hs z hz) (he z hz) (ih (z ^ 2) (seed_invariant hz).2)
  -- END PROOF

end LeanLibrary.BottcherUniqueness
