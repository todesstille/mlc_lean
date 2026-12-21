module

public import LeanLibrary.ComplexDynamics.HighStability.Defs

public section

namespace LeanLibrary.HighStability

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
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization

theorem limit_at_zero {b : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {g : ℂ → ℂ}
    (h : ∀ n, HighSeries (b n) (F n)) (hl : SeriesLimit F s g) : g 0 = 1 := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := by simp [unitBall]
  have hl' := hl.limit.tendsto_at hz
  have hc : (fun n => F (s n) 0) = fun _ => (1 : ℂ) :=
    funext fun n => (h (s n)).normalized
  rw [hc] at hl'
  exact tendsto_nhds_unique hl' tendsto_const_nhds
  -- END PROOF

end LeanLibrary.HighStability
