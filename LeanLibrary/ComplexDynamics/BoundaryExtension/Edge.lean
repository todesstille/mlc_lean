module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem edge_of_trace {p : ℕ} {b c l : ℂ} (hl : ‖l‖ = 1)
    (h : (c,l) ∈ closure (traceSet p b))
    (he : ContinuousAt (mu p) c → mu p c = l) :
    c ∈ frontier (region p b) := by
  -- BEGIN PROOF
  have hsub : traceSet p b ⊆ Prod.fst ⁻¹' closure (region p b) := by
    rintro _ ⟨x, hx, rfl⟩
    exact subset_closure hx
  refine ⟨closure_minimal hsub (isClosed_closure.preimage continuous_fst) h, ?_⟩
  intro hc
  have hloc : c ∈ locus p := connectedComponentIn_subset (locus p) b (interior_subset hc)
  have heq := he (multiplier_regular hloc).1.continuousAt
  have hmem := mu_mem p hloc
  rw [heq] at hmem
  have hlt : ‖l‖ < 1 := by simpa only [disk, mem_ball, dist_zero_right] using hmem
  exact hlt.ne hl
  -- END PROOF

end LeanLibrary.BoundaryExtension
