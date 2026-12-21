module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem mirror_at_unit (N : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    mirrorPart N u = conj (N u) := by
  -- BEGIN PROOF
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  simp [mirrorPart, hn, mirror_fixed hu]
  -- END PROOF

end LeanLibrary.ReflectedParts
