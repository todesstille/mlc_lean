module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Defs

public section

namespace LeanLibrary.ParabolicSpaceJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet

theorem jump_slope (q : ℕ) : ContinuousAt (dslope (powerJump q) 1) 1 ∧ dslope (powerJump q) 1 1 = (q:ℂ) := by
  -- BEGIN PROOF
  obtain ⟨ha, _, hd⟩ := power_jump_germ q
  exact ⟨(ha.dslope 1).continuousAt, (dslope_same _ _).trans hd.deriv⟩
  -- END PROOF

end LeanLibrary.ParabolicSpaceJet
