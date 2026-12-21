module

public import LeanLibrary.ComplexDynamics.ChildInWake.Defs

public section

namespace LeanLibrary.ChildInWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters
open LeanLibrary.SatelliteWakeMark
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicWake LeanLibrary.RadialBranch

theorem connected_side {S W M : Set ℂ} {r : ℂ} (ho : IsOpen W)
    (hf : M ∩ frontier W = {r}) (hs : IsPreconnected S)
    (hi : S ⊆ M) (hn : r ∉ S) (ht : (S ∩ W).Nonempty) : S ⊆ W := by
  -- BEGIN PROOF
  apply hs.subset_of_closure_inter_subset ho ht
  intro z hz
  by_contra hnW
  have hzF : z ∈ frontier W := ho.frontier_eq.symm ▸ ⟨hz.1, hnW⟩
  have hzR : z ∈ ({r} : Set ℂ) := hf ▸ ⟨hi hz.2, hzF⟩
  exact hn ((Set.mem_singleton_iff.mp hzR) ▸ hz.2)
  -- END PROOF

end LeanLibrary.ChildInWake
