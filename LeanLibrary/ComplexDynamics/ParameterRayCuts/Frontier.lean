module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem cut_edge {B : Set ℂ} {x : ℂ} (hb : IsClosed B) :
    frontier (connectedComponentIn Bᶜ x) ⊆ B := by
  -- BEGIN PROOF
  by_cases hx : x ∈ Bᶜ
  · have ho : IsOpen (connectedComponentIn Bᶜ x) := hb.isOpen_compl.connectedComponentIn
    intro z hz
    rw [frontier, ho.interior_eq] at hz
    by_contra hn
    exact hz.2 (LeanLibrary.PairComplement.closure_piece hx ⟨hz.1, hn⟩)
  · rw [connectedComponentIn_eq_empty hx, frontier_empty]
    exact empty_subset _
  -- END PROOF

end LeanLibrary.ParameterRayCuts
