module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem path_branch_log {A : unitInterval → ℂ} (hc : Continuous A) (ha : A 0 = 1)
    (hn : ∀ s, A s ≠ 0) : PathLog A (pathBranch A) := by
  -- BEGIN PROOF
  obtain ⟨L, hL, he, h0⟩ := square_lift (K := fun p => A p.1)
    (hc.comp continuous_fst) (fun p => hn p.1) (fun _ => ha)
  have hl : PathLog A (fun s => L (s, 0)) :=
    ⟨hL.comp (continuous_id.prodMk continuous_const), h0 0, fun s => he (s, 0)⟩
  rw [path_branch_eq hl]
  exact hl
  -- END PROOF

end LeanLibrary.RayComplement
