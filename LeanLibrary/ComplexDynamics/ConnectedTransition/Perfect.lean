module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Defs

public section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem no_isolated {S : Set ℂ} (hc : IsPreconnected S) (hn : S.Nontrivial) {y : ℂ} (hy : y ∈ S) :
    ∃ᶠ z in 𝓝[≠] y, z ∈ S := by
  -- BEGIN PROOF
  exact accPt_iff_frequently_nhdsNE.mp (hc.preperfect_of_nontrivial hn y hy)
  -- END PROOF

end LeanLibrary.ConnectedTransition
