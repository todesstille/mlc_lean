module

public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Defs

public section

namespace LeanLibrary.ImmediateCriticalValue

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback

theorem petal_connected {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) : IsConnected C.petal := by
  -- BEGIN PROOF
  exact (domain_data C.R).2.1.image C.ι (chart_parameter C Subset.rfl).1.continuousOn
  -- END PROOF

end LeanLibrary.ImmediateCriticalValue
