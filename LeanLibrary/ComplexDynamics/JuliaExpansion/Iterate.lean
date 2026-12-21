module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem boundary_iterate {c : ℂ} (hj : juliaBoundary c = Dynamics.juliaSet (quadraticMap c)) (n : ℕ) :
    MapsTo ((quadraticMap c)^[n]) (juliaBoundary c) (juliaBoundary c) := by
  -- BEGIN PROOF
  rw [hj]
  exact (Dynamics.mapsTo_juliaSet (differentiable_quadraticMap c)).iterate n
  -- END PROOF

end LeanLibrary.JuliaExpansion
