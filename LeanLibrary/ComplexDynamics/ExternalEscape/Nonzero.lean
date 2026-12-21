module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem outside_ne_zero {c z : ℂ} (hc : c ∈ mandelbrotSet) (hz : z ∈ outside c) : z ≠ 0 := by
  -- BEGIN PROOF
  rintro rfl
  exact hz (mem_mandelbrotSet_iff.mp hc)
  -- END PROOF

end LeanLibrary.ExternalEscape
