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

theorem reach_band {T : ℝ} {L : ℂ → ℂ}
    (hi : ∀ z ∈ collar (T/2), relativeShift L (z^2) = relativeShift L z)
    (hb : ∀ z ∈ puncturedBall, T/4 ≤ depth z → depth z ≤ T/2 → z ∈ midBand T)
    {n : ℕ} {z : ℂ} (hz : z ∈ collar (T/2)) (hn : T/4 ≤ (2 : ℝ)^n * depth z) :
    relativeShift L z ∈ relativeShift L '' midBand T := by
  -- BEGIN PROOF
  induction n generalizing z with
  | zero =>
    have hlo : T / 4 ≤ depth z := by simpa only [pow_zero, one_mul] using hn
    exact mem_image_of_mem _ (hb z hz.1 hlo hz.2.le)
  | succ n ih =>
    by_cases hmid : T / 4 ≤ depth z
    · exact mem_image_of_mem _ (hb z hz.1 hmid hz.2.le)
    · have hzs : z ^ 2 ∈ collar (T / 2) := by
        refine ⟨punctured_square hz.1, ?_⟩
        rw [depth_square]
        linarith
      have hns : T / 4 ≤ (2 : ℝ) ^ n * depth (z ^ 2) := by
        rw [depth_square, ← mul_assoc, ← pow_succ]
        exact hn
      rw [← hi z hz]
      exact ih hzs hns
  -- END PROOF

end LeanLibrary.InvariantScale
