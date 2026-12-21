module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem outside_invariant (c z : ℂ) :
    quadraticMap c z ∈ outside c ↔ z ∈ outside c := by
  -- BEGIN PROOF
  rw [← eval_quadraticPoly_eq_quadraticMap, outside, Polynomial.escapingSet_def]
  change z ∉ (quadraticPoly c).eval ⁻¹' (quadraticPoly c).filledJuliaSet ↔
    z ∉ (quadraticPoly c).filledJuliaSet
  rw [Polynomial.preimage_filledJuliaSet]
  -- END PROOF

end LeanLibrary.ExternalApproximants
