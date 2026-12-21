module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem boundary_julia (c : ℂ) : juliaBoundary c = Dynamics.juliaSet (quadraticMap c) := by
  -- BEGIN PROOF
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  rw [juliaBoundary, filled, ← Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet hd,
    eval_quadraticPoly_eq_quadraticMap]
  -- END PROOF

end LeanLibrary.JuliaExpansion
