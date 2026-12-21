module

public import LeanLibrary.ComplexDynamics.RayTestDisk.Defs

public section

namespace LeanLibrary.RayTestDisk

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
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission

theorem reciprocal_range {D : ℝ} {v : ℂ} (hd : 2 ≤ D) (hv : 1/(2*D) < v.re) :
    v ≠ 0 ∧ 0 < (v⁻¹).re ∧ ‖v⁻¹‖ < 2*D := by
  -- BEGIN PROOF
  have hD : 0 < 2 * D := by linarith
  have hp := (one_div_pos.mpr hD).trans hv
  have hn : v ≠ 0 := by
    intro he
    simp [he] at hp
  refine ⟨hn, ?_, ?_⟩
  · rw [Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.mpr hn)
  · have hb : (2 * D)⁻¹ < v.re := by simpa only [one_div] using hv
    rw [norm_inv, ← inv_inv (2 * D)]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hn) (inv_pos.mpr hD)).mpr
      (hb.trans_le (Complex.re_le_norm v))
  -- END PROOF

end LeanLibrary.RayTestDisk
