module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem disk_origin : AnalyticAt ℂ diskParam 0 ∧ deriv diskParam 0 ≠ 0 ∧
    diskParam 0 = 0 ∧ diskParam '' ball (0 : ℂ) 1 ⊆ domainV := by
  -- BEGIN PROOF
  obtain ⟨hd, _, hm⟩ := diskParam_geometry
  obtain ⟨hz, hdz, _, _, _⟩ := diskParam_jets
  refine ⟨hd.analyticAt (ball_mem_nhds _ zero_lt_one), ?_, hz, hm.image_subset⟩
  rw [hdz]
  norm_num
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
