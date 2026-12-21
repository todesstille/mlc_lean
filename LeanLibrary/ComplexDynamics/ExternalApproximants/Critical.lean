module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem critical_inside {c : ℂ} (hc : c ∈ mandelbrotSet)
    (hi : quadraticMap c 0 ∈ outside c ↔ (0 : ℂ) ∈ outside c) :
    c ∉ outside c := by
  -- BEGIN PROOF
  have he : quadraticMap c 0 = c := by simp [quadraticMap_def]
  intro hout
  have hzero : (0 : ℂ) ∈ outside c := hi.mp (he.symm ▸ hout)
  exact hzero (mem_mandelbrotSet_iff.mp hc)
  -- END PROOF

end LeanLibrary.ExternalApproximants
