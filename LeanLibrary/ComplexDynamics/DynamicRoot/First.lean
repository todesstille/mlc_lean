module

public import LeanLibrary.ComplexDynamics.DynamicRoot.Defs

public section

namespace LeanLibrary.DynamicRoot

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit

theorem pull_leaf {ι : Type} {p : ι → ι → ℂ} {σ : ι → ι} {o : ι} {n : ℕ}
    (hv : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ σ^[k] o = i)
    (hd : ∀ k : ℕ, 0 < k → k < n → σ^[k] o ≠ o)
    (hp : ∀ i, i ≠ o → IsLeafAt p (σ i) → IsLeafAt p i)
    (hl : ∃ j, IsLeafAt p j) : IsLeafAt p (σ o) := by
  -- BEGIN PROOF
  have back (m : ℕ) : m + 1 ≤ n → IsLeafAt p (σ^[m + 1] o) → IsLeafAt p (σ o) := by
    induction m with
    | zero =>
      intro _ hleaf
      simpa only [zero_add, iterate_one] using hleaf
    | succ m ih =>
      intro hm hleaf
      rw [iterate_succ_apply'] at hleaf
      exact ih (by omega) (hp _ (hd (m + 1) (by omega) (by omega)) hleaf)
  obtain ⟨j, hj⟩ := hl
  obtain ⟨k, hk, hkn, he⟩ := hv j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact back m hkn (he.symm ▸ hj)
  -- END PROOF

end LeanLibrary.DynamicRoot
