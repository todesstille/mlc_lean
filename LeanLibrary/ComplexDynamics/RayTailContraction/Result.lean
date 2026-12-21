module

public import LeanLibrary.ComplexDynamics.RayTailContraction.Start
public import LeanLibrary.ComplexDynamics.RayTailContraction.Split
public import LeanLibrary.ComplexDynamics.RayTailContraction.ForwardHalf
public import LeanLibrary.ComplexDynamics.RayTailContraction.ImageBound
public import LeanLibrary.ComplexDynamics.RayTailContraction.LastBand
public import LeanLibrary.ComplexDynamics.RayTailContraction.Combine
public import LeanLibrary.ComplexDynamics.RayTailContraction.Reach

public section
noncomputable section

namespace LeanLibrary.RayTailContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand

variable {g f V : ℂ → ℂ} {T D ε : ℝ}

theorem tail_step (h : ExpandingBand g f V T D ε) {n : ℕ} (ih : tailBound g T D ε n) :
    tailBound g T D ε (n+1) := by
  intro u hu t s ht hts hs hh
  rcases le_or_gt s (D*t) with hv | hv
  · exact (h.band u hu t s ht hts hs hv).trans (half_le_self h.positive.le)
  obtain ⟨hl,hr,hi,hk,he⟩ := tail_split h.scale ht hs hv hh
  have ha := ih u hu t (s/D) ht hl (hr.trans_lt hs) hi
  have hb := image_bound h ih hu ht hs hv hk he
  have hx := h.expands u hu t ht (hts.trans_lt hs)
  exact combine_halves (half_from_image h.positive hx ha hb)
    (tail_last_band h hu (ht.trans_le hts) hs hr he)

theorem contract_tail (h : ExpandingBand g f V T D ε) : smallTail g T ε := by
  apply tail_reach h.scale
  intro n
  induction n with
  | zero => exact tail_zero g T D h.positive
  | succ n ih => exact tail_step h ih

end LeanLibrary.RayTailContraction
