module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem bounded_graph {p : ℕ} {c : ℂ} (h : locus p ⊆ mandelbrotSet) :
    IsCompact (closure (region p c)) ∧ closure (region p c) ⊆ mandelbrotSet := by
  -- BEGIN PROOF
  have hsub : closure (region p c) ⊆ mandelbrotSet :=
    closure_minimal ((connectedComponentIn_subset (locus p) c).trans h)
      Complex.isClosed_mandelbrotSet
  exact ⟨Complex.isCompact_mandelbrotSet.of_isClosed_subset isClosed_closure hsub, hsub⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
