module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem interior_pull (c : ℂ) : (quadraticMap c) ⁻¹' interior (filled c) ⊆ interior (filled c) := by
  -- BEGIN PROOF
  apply interior_maximal _ (isOpen_interior.preimage (differentiable_quadraticMap c).continuous)
  intro z hz
  apply (filled_iter_iff c z 1).mp
  rw [Function.iterate_one]
  exact interior_subset hz
  -- END PROOF

end LeanLibrary.ImmediateRegion
