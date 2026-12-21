module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem outside_connected {V F : Set ℂ} (hf : IsPreconnected F) (hv : IsPreconnected V)
    (hi : (closure V ∩ F).Nonempty) : IsPreconnected (F ∪ V) := by
  -- BEGIN PROOF
  obtain ⟨z, hz, hzF⟩ := hi
  have hp : IsPreconnected (insert z V) := by
    refine hv.subset_closure (fun _ hw => mem_insert_of_mem _ hw) ?_
    intro w hw
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact hz
    · exact subset_closure hw
  have h := IsPreconnected.union z hzF (mem_insert z V) hf hp
  rwa [Set.union_insert, Set.insert_eq_of_mem (Or.inl hzF)] at h
  -- END PROOF

end LeanLibrary.WakeSeparation
