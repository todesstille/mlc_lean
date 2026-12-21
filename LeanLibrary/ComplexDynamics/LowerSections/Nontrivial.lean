module

public import LeanLibrary.ComplexDynamics.LowerSections.Defs

public section

namespace LeanLibrary.LowerSections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition

theorem limit_nontrivial {S : Set ℂ} {s : ℂ} (hc : s ∈ closure S) (hn : s ∉ S) : S.Nontrivial := by
  -- BEGIN PROOF
  by_contra ht
  have hs : IsClosed S := (Set.not_nontrivial_iff.mp ht).isClosed
  exact hn (hs.closure_eq ▸ hc)
  -- END PROOF

end LeanLibrary.LowerSections
