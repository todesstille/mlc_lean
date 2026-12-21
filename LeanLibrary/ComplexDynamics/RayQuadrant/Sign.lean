module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

namespace LeanLibrary.RayQuadrant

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
open LeanLibrary.BottcherUniqueness

theorem square_sign {v : ℂ} (hv : (v^2).im < 0) : v.re ≠ 0 ∧ (0 ≤ v.re → fourth v) := by
  -- BEGIN PROOF
  have hp : v.re * v.im < 0 := by
    rw [pow_two, Complex.mul_im, mul_comm v.im v.re] at hv
    linarith
  have hn : v.re ≠ 0 := by
    intro he
    rw [he, zero_mul] at hp
    exact (lt_irrefl _) hp
  refine ⟨hn, fun hr => ⟨lt_of_le_of_ne hr hn.symm, ?_⟩⟩
  exact lt_of_not_ge (fun hi => hp.not_ge (mul_nonneg hr hi))
  -- END PROOF

end LeanLibrary.RayQuadrant
