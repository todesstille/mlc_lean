module

public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Defs

public section

namespace LeanLibrary.HighSeriesLimit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability

theorem high_limit_one {c : ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ}
    (h : HighChain c F) (hl : SeriesLimit F s g)
    (he : ∀ z ∈ unitBall, g z ^ 2 = scaledRadicand c g z) : g 0 = 1 := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have ht := hl.limit.tendsto_at hz
  have hre : Tendsto (fun n => (F (s n) 0).re) atTop (𝓝 (g 0).re) :=
    (Complex.continuous_re.tendsto (g 0)).comp ht
  have hpos : 1 ≤ (g 0).re := ge_of_tendsto hre
    (Eventually.of_forall fun n => (h.valid (s n)).start.2)
  have hn : g 0 ≠ 0 := by
    intro hg
    rw [hg, Complex.zero_re] at hpos
    exact (not_le_of_gt zero_lt_one) hpos
  have hs := he 0 hz
  simp only [scaledRadicand, radiusStep, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] at hs
  have hmul : g 0 * (g 0 - 1) = 0 := by linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn)
  -- END PROOF

end LeanLibrary.HighSeriesLimit
