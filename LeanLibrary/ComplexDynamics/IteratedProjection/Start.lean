module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem empty_passage {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} (R : ℂ → ℂ) {a : ℂ} (ha : LeftPoint P a) :
    Passage P R a 0 0 := by
  -- BEGIN PROOF
  refine ⟨le_rfl, by simp, ?_, by simpa using ha, ?_⟩
  · intro j hj
    have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa using (show a ∈ V \ {0} from ⟨P.domain ha.1, left_nonzero ha⟩)
  · exact Eventually.of_forall (fun z => by simp)
  -- END PROOF

end LeanLibrary.IteratedProjection
