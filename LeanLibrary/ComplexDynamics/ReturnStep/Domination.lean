module

public import LeanLibrary.ComplexDynamics.ReturnStep.Defs

public section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

theorem segment_mono {f : ℂ → ℂ} {V : Set ℂ} {W : Set ℂ} {a : ℂ} {n : ℕ} (hs : Segment f V a n) (hv : V ⊆ W) :
    Segment f W a n := by
  -- BEGIN PROOF
  exact fun j hj => hv (hs j hj)
  -- END PROOF

end LeanLibrary.ReturnStep
