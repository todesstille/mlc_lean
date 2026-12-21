module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem inverse_negative {F P N : ℂ → ℂ} {r : ℝ} (h : SplitOn F P N r) {z : ℂ} (hz : z ≠ 0)
    (ht : ‖z‖ < 1/r) : DifferentiableAt ℂ (fun w : ℂ => N w⁻¹) (conj z) := by
  -- BEGIN PROOF
  have hc : conj z ≠ 0 := by simpa using hz
  have ha : AnalyticAt ℂ N ((conj z)⁻¹) := h.outer _ (mirror_outside h.positive hz ht)
  exact ha.differentiableAt.comp (conj z) (differentiableAt_inv hc)
  -- END PROOF

end LeanLibrary.ReflectedParts
