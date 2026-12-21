module

public import LeanLibrary.ComplexDynamics.ReturnStep.Join
public import LeanLibrary.ComplexDynamics.ReturnStep.Zero
public import LeanLibrary.ComplexDynamics.ReturnStep.Domination
public import LeanLibrary.ComplexDynamics.ReturnStep.Right
public import LeanLibrary.ComplexDynamics.ReturnStep.Time
public import LeanLibrary.ComplexDynamics.ReturnStep.Endpoint
public import LeanLibrary.ComplexDynamics.ReturnStep.Segment
public import LeanLibrary.ComplexDynamics.ReturnStep.Nonzero
public import LeanLibrary.ComplexDynamics.ReturnStep.Step
public import LeanLibrary.ComplexDynamics.ReturnStep.Width

public section
noncomputable section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

variable {f R : ℂ → ℂ} {V U : Set ℂ} {P : PetalData f V} {a y : ℂ} {m k : ℕ}

theorem shifted_step (hk : 0 < k) (ha : LeftPoint P a)
    (hm : Shift P a y m) (hc : Crossing P k y)
    (hp : project P (f^[k] y) = R (project P a)) :
    ValidStep P R a (m+k) := by
  have he := return_endpoint hm k
  have hf : LeftPoint P (f^[m+k] a) := he.symm ▸ hc.finish
  have hs := physical_segment hm hc (fun hx hy => join_segment hx hy)
  exact make_step hk hc (real_time ha hm (after_exit hk hc))
    (avoid_fixed P.fixed hs (left_nonzero hf)) he hp

theorem lift_one (h : Restricted P k R U) (ha : LeftPoint P a)
    (hu : project P a ∈ U) (hn : project P a ≠ 0) :
    ∃ n : ℕ, ValidStep P R a n := by
  obtain ⟨z,hc,hp,hq⟩ := h.represents _ hu hn
  obtain ⟨l,hl,_⟩ := reach P ha hc.start hc.right hp
  exact ⟨l+k,shifted_step h.positive ha hl hc hq⟩

end LeanLibrary.ReturnStep
