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

theorem pieces_connected {B C : Set ℂ} (hb : IsConnected B) (hc : IsConnected C)
    (hm : (B ∩ C).Nonempty) : IsPreconnected (B ∪ C) := by
  -- BEGIN PROOF
  exact IsPreconnected.union' hm hb.isPreconnected hc.isPreconnected
  -- END PROOF

end LeanLibrary.LowerSections
