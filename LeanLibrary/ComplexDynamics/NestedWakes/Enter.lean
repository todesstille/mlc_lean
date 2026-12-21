module

public import LeanLibrary.ComplexDynamics.NestedWakes.Defs

public section

namespace LeanLibrary.NestedWakes

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark
open LeanLibrary.WakeSeparation

theorem side_enters {S W : Set ℂ} (hs : IsPreconnected S) (ho : IsOpen W)
    (hd : Disjoint S (frontier W)) (hi : (S ∩ W).Nonempty) : S ⊆ W := by
  -- BEGIN PROOF
  have hcover : S ⊆ W ∪ (closure W)ᶜ := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inl hw
    · refine Or.inr fun hc => Set.disjoint_left.mp hd hz ?_
      rw [ho.frontier_eq]
      exact ⟨hc, hw⟩
  have hdis : S ∩ (W ∩ (closure W)ᶜ) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2.2 (subset_closure hz.2.1)
  apply (isPreconnected_iff_subset_of_disjoint.mp hs _ _ ho
    isClosed_closure.isOpen_compl hcover hdis).resolve_right
  intro hc
  obtain ⟨z, hzS, hzW⟩ := hi
  exact hc hzS (subset_closure hzW)
  -- END PROOF

end LeanLibrary.NestedWakes
