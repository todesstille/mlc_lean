module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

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

theorem square_collar {z : ℂ} {T : ℝ} (hz : z ∈ collar (T/2))
    (he : depth (z^2) = 2 * depth z) : z ∈ collar T ∧ z^2 ∈ collar T := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := fun hzero ↦ hz.1.2 (mem_singleton_iff.mpr hzero)
  have hp : 0 < depth z :=
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz.1.1))
  have hb : depth z < T / 2 := hz.2
  exact ⟨⟨hz.1, by linarith⟩, ⟨punctured_square hz.1, by linarith⟩⟩
  -- END PROOF

end LeanLibrary.ExteriorCollar
