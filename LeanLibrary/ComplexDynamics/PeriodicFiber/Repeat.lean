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

theorem square_repeat {u : ℂ} (h : ¬ Injective (fun i : ℕ => squareIter i u)) :
    ∃ m k : ℕ, 0 < k ∧ squareIter m u = squareIter (m+k) u := by
  -- BEGIN PROOF
  unfold Injective at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact ⟨i, j - i, Nat.sub_pos_of_lt hij, by rwa [Nat.add_sub_of_le hij.le]⟩
  · exact ⟨j, i - j, Nat.sub_pos_of_lt hji, by
      rw [Nat.add_sub_of_le hji.le]
      exact he.symm⟩
  -- END PROOF

end LeanLibrary.PeriodicFiber
