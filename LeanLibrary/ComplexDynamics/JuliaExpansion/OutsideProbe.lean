module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem outside_probe {c x : ℂ} {r : ℝ} (hx : x ∈ juliaBoundary c) (hr : 0 < r) :
    ∃ w ∈ outside c, dist w x < r := by
  -- BEGIN PROOF
  rw [juliaBoundary, frontier_eq_closure_inter_closure] at hx
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hx.2 r hr
  exact ⟨w, outside_iff.mpr hw, dist_comm w x ▸ hd⟩
  -- END PROOF

end LeanLibrary.JuliaExpansion
