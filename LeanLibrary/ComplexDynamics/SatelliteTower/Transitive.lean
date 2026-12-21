module

public import LeanLibrary.ComplexDynamics.SatelliteTower.Defs

public section

namespace LeanLibrary.SatelliteTower

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays
open LeanLibrary.SatelliteSector
open LeanLibrary.NestedWakes

theorem nested_closures {W : ℕ → Set ℂ} (h : ∀ i, closure (W (i+1)) ⊆ W i)
    {i j : ℕ} (hij : i < j) : closure (W j) ⊆ W i := by
  -- BEGIN PROOF
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : i = j
    · subst j
      exact h i
    · exact (h j).trans (subset_closure.trans (ih (by omega)))
  -- END PROOF

end LeanLibrary.SatelliteTower
