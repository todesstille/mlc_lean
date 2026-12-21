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

theorem side_avoids {S W : Set ℂ} {r : ℂ} (hs : IsPreconnected S) (ho : IsOpen W)
    (hd : Disjoint S (frontier W)) (hr : r ∈ S) (hn : r ∉ W) : Disjoint S (closure W) := by
  -- BEGIN PROOF
  have hsub : closure W ∩ S ⊆ W := by
    intro z hz
    by_contra hnW
    have hzF : z ∈ frontier W := ho.frontier_eq.symm ▸ ⟨hz.1, hnW⟩
    exact Set.disjoint_left.mp hd hz.2 hzF
  refine Set.disjoint_left.mpr ?_
  intro z hz hzc
  have hmeet : (S ∩ W).Nonempty := ⟨z, hz, hsub ⟨hzc, hz⟩⟩
  exact hn (hs.subset_of_closure_inter_subset ho hmeet hsub hr)
  -- END PROOF

end LeanLibrary.NestedWakes
