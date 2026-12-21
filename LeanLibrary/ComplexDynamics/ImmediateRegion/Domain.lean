module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem domain_data (R : ℝ) : IsOpen (halfDomain R) ∧ IsConnected (halfDomain R) ∧
    IsSimplyConnected (halfDomain R) := by
  -- BEGIN PROOF
  have hc : Convex ℝ (halfDomain R) := convex_halfSpace_re_gt R
  have hn : (halfDomain R).Nonempty := by
    refine ⟨((R + 1 : ℝ) : ℂ), ?_⟩
    change R < (((R + 1 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    linarith
  have : ContractibleSpace (halfDomain R) := hc.contractibleSpace hn
  exact ⟨isOpen_lt continuous_const Complex.continuous_re, hc.isConnected hn,
    SimplyConnectedSpace.ofContractible _⟩
  -- END PROOF

end LeanLibrary.ImmediateRegion
