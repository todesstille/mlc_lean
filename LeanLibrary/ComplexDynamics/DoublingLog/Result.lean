module

public import LeanLibrary.ComplexDynamics.DoublingLog.Strip
public import LeanLibrary.ComplexDynamics.DoublingLog.Connected
public import LeanLibrary.ComplexDynamics.DoublingLog.Kernel
public import LeanLibrary.ComplexDynamics.DoublingLog.Continuous
public import LeanLibrary.ComplexDynamics.DoublingLog.Unit
public import LeanLibrary.ComplexDynamics.DoublingLog.Adjust
public import LeanLibrary.ComplexDynamics.DoublingLog.Reconstruct
public import LeanLibrary.ComplexDynamics.DoublingLog.Height

public section
noncomputable section

namespace LeanLibrary.DoublingLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar

variable {T : ℝ} {j : ℂ → ℂ}

theorem exact_doubling (h : CollarMap T j) : ∃ L, Doubling T j L := by
  obtain ⟨L,hc,he⟩ := h.ratio
  have hs := collar_connected (half_pos h.positive) (fun _ => exp_strip)
  obtain ⟨b,hb,hd⟩ := constant_log hs (defect_continuous hc) (defect_exp h he)
  exact ⟨_,adjust_log hc he hb hd⟩

end LeanLibrary.DoublingLog
