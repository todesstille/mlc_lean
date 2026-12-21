module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Julia
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Iterate
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Compact
public import LeanLibrary.ComplexDynamics.JuliaExpansion.OutsideProbe
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Quarter
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Estimate
public import LeanLibrary.ComplexDynamics.JuliaExpansion.OmitFar
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Uniform
public import LeanLibrary.ComplexDynamics.JuliaExpansion.Bounded

public section
noncomputable section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

variable {c : ℂ}

theorem boundary_growth (hs : postSeparated c) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ juliaBoundary c,
      4 < ‖deriv ((quadraticMap c)^[n]) x‖ := by
  obtain ⟨R,hr,hf⟩ := hs
  obtain ⟨K,hK⟩ := boundary_bounded (boundary_compact c)
  have he := uniform_escape_probe (boundary_compact c) (by positivity : 0 < R/16)
    (fun _ hx => outside_probe hx (by positivity)) (K+R)
  filter_upwards [he] with n hn
  intro x hx
  have hy := boundary_iterate (boundary_julia c) n hx
  obtain ⟨H,h⟩ := disk_inverse hr (hf _ hy)
  obtain ⟨w,hw,hl⟩ := hn x hx
  exact forward_estimate h hr hw (inverse_omission h hr (omit_far h hr (hK _ hy) hl))

end LeanLibrary.JuliaExpansion
