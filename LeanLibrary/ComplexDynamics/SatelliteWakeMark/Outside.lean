module

public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Defs

public section

namespace LeanLibrary.SatelliteWakeMark

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters

theorem root_not_open {a b : ℝ} {m : ℕ} {r : ℂ} (h : WakeData a b m r) :
    r ∉ openWake a b r := by
  -- BEGIN PROOF
  have hr : r ∈ wakeBoundary a b r := Or.inl (Set.mem_insert _ _)
  intro hw
  exact (connectedComponentIn_subset _ _ hw) hr
  -- END PROOF

end LeanLibrary.SatelliteWakeMark
