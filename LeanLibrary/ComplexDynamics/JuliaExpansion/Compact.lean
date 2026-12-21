module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem boundary_compact (c : ℂ) : IsCompact (juliaBoundary c) := by
  -- BEGIN PROOF
  exact (filled_compact c).of_isClosed_subset isClosed_frontier
    (filled_compact c).isClosed.frontier_subset
  -- END PROOF

end LeanLibrary.JuliaExpansion
