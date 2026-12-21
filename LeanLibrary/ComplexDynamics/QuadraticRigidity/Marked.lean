module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Defs

public section

namespace LeanLibrary.QuadraticRigidity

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
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits

theorem repelling_in_julia {c x : ℂ} {m : ℕ} (hm : 0 < m) (hp : IsPeriodicPt (quadraticMap c) m x)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m]) x‖) :
    x ∈ Dynamics.juliaSet (quadraticMap c) := by
  -- BEGIN PROOF
  exact Dynamics.mem_juliaSet_of_isPeriodicPt_of_one_lt_norm_deriv
    (differentiable_quadraticMap c) hm hp hr
  -- END PROOF

end LeanLibrary.QuadraticRigidity
