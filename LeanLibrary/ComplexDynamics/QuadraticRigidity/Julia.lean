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

theorem boundary_eq_julia (c : ℂ) : juliaBoundary c = Dynamics.juliaSet (quadraticMap c) := by
  -- BEGIN PROOF
  rw [← eval_quadraticPoly_eq_quadraticMap c]
  exact (Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet
    (P := quadraticPoly c) (by simp)).symm
  -- END PROOF

end LeanLibrary.QuadraticRigidity
