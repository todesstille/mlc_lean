module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem mirror_fixed {u : ℂ} (hu : ‖u‖ = 1) : mirrorPoint u = u := by
  -- BEGIN PROOF
  have he : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  exact inv_eq_of_mul_eq_one_left he
  -- END PROOF

end LeanLibrary.CollarLaurent
