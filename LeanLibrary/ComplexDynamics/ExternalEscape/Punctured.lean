module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem square_iter_domain {z : ℂ} (hz : z ∈ puncturedBall) (n : ℕ) :
    squareIter n z ∈ puncturedBall := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
  have hp : (2 : ℕ)^n ≠ 0 := pow_ne_zero _ (by decide)
  refine ⟨?_, ?_⟩
  · apply mem_ball_zero_iff.mpr
    rw [squareIter, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1) hp
  · simpa only [mem_singleton_iff, squareIter] using pow_ne_zero ((2 : ℕ)^n) hn
  -- END PROOF

end LeanLibrary.ExternalEscape
