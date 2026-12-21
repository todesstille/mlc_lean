module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem touches_wall {U V F : Set ℂ} (hu : IsOpen U) (hv : IsOpen V) (hne : U.Nonempty) (hne' : V.Nonempty)
    (he : Uᶜ = F ∪ V) : (closure V ∩ F).Nonempty := by
  -- BEGIN PROOF
  have hsub : V ⊆ Uᶜ := fun _ hz => he.symm ▸ Or.inr hz
  have hclosure := closure_minimal hsub hu.isClosed_compl
  by_contra hn
  have hclosed : IsClosed V := by
    apply isClosed_of_closure_subset
    intro z hz
    have hc := hclosure hz
    rw [he] at hc
    exact hc.elim (fun hF => (hn ⟨z, hz, hF⟩).elim) id
  rcases isClopen_iff.mp ⟨hclosed, hv⟩ with hempty | huniv
  · exact hne'.ne_empty hempty
  · obtain ⟨z, hz⟩ := hne
    exact hsub (huniv.symm ▸ mem_univ z) hz
  -- END PROOF

end LeanLibrary.WakeSeparation
