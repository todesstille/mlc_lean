module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Defs

public section

namespace LeanLibrary.UniformRayBand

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

theorem band_shifts {v : ℕ → ℝ} {D : ℝ} (hv : ∀ i, v i ∈ Icc (1 : ℝ) D) :
    containedShifts (fun i => (v i : ℂ)) := by
  -- BEGIN PROOF
  refine ⟨Complex.ofReal '' Icc (1 : ℝ) D, isCompact_Icc.image Complex.continuous_ofReal,
    ?_, Eventually.of_forall (fun i => ⟨v i, hv i, rfl⟩)⟩
  rintro _ ⟨x, hx, rfl⟩
  change 0 < (x : ℂ).re
  rw [Complex.ofReal_re]
  exact zero_lt_one.trans_le hx.1
  -- END PROOF

end LeanLibrary.UniformRayBand
