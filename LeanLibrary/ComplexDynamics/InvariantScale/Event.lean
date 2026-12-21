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

theorem depth_event {T : ℝ} {z : ℂ} (hz : z ∈ puncturedBall) :
    ∃ n : ℕ, T/4 ≤ (2 : ℝ)^n * depth z := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T/4 / depth z) (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, ((div_lt_iff₀ (depth_pos hz)).mp hn).le⟩
  -- END PROOF

end LeanLibrary.InvariantScale
