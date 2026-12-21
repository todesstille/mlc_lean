module

public import LeanLibrary.ComplexDynamics.RationalLanding.Defs

public section

namespace LeanLibrary.RationalLanding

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

theorem direction_repeats {u : ℂ} (ho : IsOfFinOrder u) :
    ∃ m n : ℕ, m < n ∧ squareIter m u = squareIter n u := by
  -- BEGIN PROOF
  have hp : MapsTo (fun m => squareIter m u) univ (Submonoid.powers u : Set ℂ) :=
    fun m _ => (Submonoid.mem_powers_iff _ _).mpr ⟨2 ^ m, rfl⟩
  obtain ⟨m, _, n, _, hne, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hp ho.finite_powers
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨m, n, hlt, he⟩
  · exact ⟨n, m, hgt, he.symm⟩
  -- END PROOF

end LeanLibrary.RationalLanding
