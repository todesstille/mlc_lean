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

theorem closed_side {S W M : Set ℂ} {r : ℂ} (ho : IsOpen W) (hf : M ∩ frontier W = {r})
    (hi : closure S ⊆ M) (hs : S ⊆ W) : closure S \ {r} ⊆ W := by
  -- BEGIN PROOF
  rintro z ⟨hz, hzr⟩
  by_contra hn
  have hb : z ∈ frontier W := by
    rw [frontier, ho.interior_eq]
    exact ⟨closure_mono hs hz, hn⟩
  apply hzr
  rw [← hf]
  exact ⟨hi hz, hb⟩
  -- END PROOF

end LeanLibrary.ChildInWake
