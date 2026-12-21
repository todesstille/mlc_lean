module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate

theorem exp_identity {x t : ℝ} (ht : 0 < t) (hx : x = - Real.log t) :
    t = Real.exp (-x) := by
  -- BEGIN PROOF
  rw [hx, neg_neg, Real.exp_log ht]
  -- END PROOF

end LeanLibrary.ExternalPotential
