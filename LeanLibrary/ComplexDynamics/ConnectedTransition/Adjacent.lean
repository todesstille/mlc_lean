module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Defs

public section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem germ_adjacent {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {k : ℕ} {y : ℂ} (hg : CommutesAt P R k y) :
    Adjacent P R k y := by
  -- BEGIN PROOF
  have he : {z | R (project P z) = project P (f^[k] z)} ∈ 𝓝 y := hg
  obtain ⟨S, hsub, ho, hy⟩ := _root_.mem_nhds_iff.mp he
  exact ⟨S, ho, subset_closure hy, fun z hz => hsub hz⟩
  -- END PROOF

end LeanLibrary.ConnectedTransition
