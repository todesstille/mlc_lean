module

public import LeanLibrary.ComplexDynamics.InvariantScale.Defs

public section

namespace LeanLibrary.InvariantScale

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
open LeanLibrary.DoublingLog

theorem shift_identity {T : ℝ} {j L : ℂ → ℂ} (h : Doubling T j L) {z : ℂ} (hz : z ∈ collar T) :
    z * Complex.exp ((depth z : ℂ) * (1 - relativeShift L z)) = j z := by
  -- BEGIN PROOF
  have hn : (depth z : ℂ) ≠ 0 := by exact_mod_cast (depth_pos hz.1).ne'
  have he : (depth z : ℂ) * (1 - relativeShift L z) = L z := by
    rw [relativeShift, sub_sub_cancel]
    field_simp [hn]
  rw [he]
  exact (recover_value h hz).symm
  -- END PROOF

end LeanLibrary.InvariantScale
