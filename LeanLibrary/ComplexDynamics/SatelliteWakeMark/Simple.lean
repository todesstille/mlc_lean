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

theorem short_mark_simple {n p : ℕ} {r x : ℂ} (h : Parabolic n r) (ht : UnitTime r x n)
    (hp : minimalPeriod (quadraticMap r) x = p) (hs : p < n) :
    deriv ((quadraticMap r)^[p]) x ≠ 1 := by
  -- BEGIN PROOF
  have hn : IsPeriodicPt (quadraticMap r) n x := ht.2.1
  have hp' : 0 < p := hp ▸ hn.minimalPeriod_pos ht.1
  have hfix : (quadraticMap r)^[p] x = x := hp ▸ iterate_minimalPeriod
  intro he
  exact (not_le_of_gt hs) ((least_return h).2 ⟨x, hp', hfix, he⟩)
  -- END PROOF

end LeanLibrary.SatelliteWakeMark
