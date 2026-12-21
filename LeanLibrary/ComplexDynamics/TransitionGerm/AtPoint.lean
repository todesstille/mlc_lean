module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem commutes_point {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {n : ℕ} {a : ℂ} (hc : CommutesAt P R n a) :
    project P (f^[n] a) = R (project P a) := by
  -- BEGIN PROOF
  exact (Eventually.self_of_nhds hc).symm
  -- END PROOF

end LeanLibrary.TransitionGerm
