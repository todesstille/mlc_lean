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

theorem piece_in_child {n : ℕ} {r : ℂ} {H S : Set ℂ} (h : IsRoot n H r)
    (hs : IsConnected S) (hi : S ⊆ locus n) (hr : r ∈ closure S) : S ⊆ H := by
  -- BEGIN PROOF
  obtain ⟨a, ha⟩ := hs.nonempty
  have hSJ : S ⊆ region n a := hs.isPreconnected.subset_connectedComponentIn ha hi
  have hJ : LeanLibrary.MilnorUniformization.IsComponent n (region n a) := ⟨a, hi ha, rfl⟩
  have hn : r ∉ interior mandelbrotSet := (HyperbolicBoundary.frontier_subset h.1 h.2.1).2
  have hrJ : r ∈ frontier (region n a) := by
    refine ⟨closure_mono hSJ hr, fun hr' => hn ?_⟩
    exact locus_interior n (connectedComponentIn_subset (locus n) a (interior_subset hr'))
  obtain ⟨J, _, huniq⟩ := unique_root_component h.2.2
  have hEq : region n a = H := (huniq _ ⟨hJ, hrJ, h.2.2⟩).trans (huniq H h).symm
  simpa only [hEq] using hSJ
  -- END PROOF

end LeanLibrary.ChildInWake
