module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Defs

public section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

theorem cut_criterion {B : Set ℂ} {x y r : ℂ} (hb : IsClosed B)
    (hx : x ∉ B) (hy : y ∉ B)
    (ht : ∀ z ∈ mandelbrotSet, z ≠ r → z ∉ B)
    (hi : frontier (connectedComponentIn Bᶜ x) ⊆ B) (hn : y ∉ closure (connectedComponentIn Bᶜ x)) :
    ∃ W : Set ℂ, IsOpen W ∧ (mandelbrotSet ∩ frontier W).Finite ∧ x ∈ W ∧ y ∉ closure W := by
  -- BEGIN PROOF
  refine ⟨connectedComponentIn Bᶜ x, hb.isOpen_compl.connectedComponentIn, ?_,
    mem_connectedComponentIn hx, hn⟩
  apply (Set.finite_singleton r).subset
  intro z hz
  apply Set.mem_singleton_iff.mpr
  by_contra he
  exact ht z hz.1 he (hi hz.2)
  -- END PROOF

end LeanLibrary.ParameterRayCuts
