module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem cancel_coordinate {u v d : ℂ} (hd : d ≠ 0) (h : v*d = d*u) : u = v := by
  -- BEGIN PROOF
  apply mul_left_cancel₀ hd
  calc
    d*u = v*d := h.symm
    _ = d*v := mul_comm _ _
  -- END PROOF

end LeanLibrary.PeriodicLift
