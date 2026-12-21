module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem exterior_open : IsOpen ellipseᶜ ∧ (1 : ℂ) ∈ ellipse ∧ (-1 : ℂ) ∈ ellipse := by
  -- BEGIN PROOF
  have hclosed : IsClosed ellipse := by
    unfold ellipse
    exact isClosed_le (by fun_prop) continuous_const
  exact ⟨hclosed.isOpen_compl, by norm_num [ellipse], by norm_num [ellipse]⟩
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
