module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem disk_section {p : ℕ} (h : IsCoveringMap (projection p))
    (hs : SimplyConnectedSpace disk) (hl : LocallyPathConnectedSpace disk) (x : locus p) :
    ∃ s : disk → locus p, Continuous s ∧ s (projection p x) = x ∧
      ∀ y, projection p (s y) = y := by
  -- BEGIN PROOF
  letI : SimplyConnectedSpace disk := hs
  letI : LocallyPathConnectedSpace disk := hl
  obtain ⟨s, ⟨hbase, hproj⟩, _⟩ :=
    h.existsUnique_continuousMap_lifts (ContinuousMap.id disk) (projection p x) x rfl
  exact ⟨s, s.continuous, hbase, fun y => congrFun hproj y⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
