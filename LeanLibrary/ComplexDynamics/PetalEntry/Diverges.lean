module

public import LeanLibrary.ComplexDynamics.PetalEntry.Defs

public section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

theorem growth_atTop {u : ℕ → ℝ} (h : ∃ N : ℕ, ∀ l : ℕ, u N + (l:ℝ)/2 ≤ u (N+l)) :
    Tendsto u atTop atTop := by
  -- BEGIN PROOF
  obtain ⟨N, hN⟩ := h
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * (b - u N))
  filter_upwards [eventually_ge_atTop (N + L)] with n hn
  have hle : L ≤ n - N := by omega
  have hle' : (L : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast hle
  have hg := hN (n - N)
  have he : N + (n - N) = n := by omega
  rw [he] at hg
  linarith
  -- END PROOF

end LeanLibrary.PetalEntry
