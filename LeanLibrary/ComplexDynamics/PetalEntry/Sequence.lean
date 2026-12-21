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

theorem growth_from {u : ℕ → ℝ} {N : ℕ} (h : ∀ i ≥ N, u i + 1/2 ≤ u (i+1)) (l : ℕ) :
    u N + (l:ℝ)/2 ≤ u (N+l) := by
  -- BEGIN PROOF
  induction l with
  | zero => simp
  | succ l ih =>
    have hb := h (N+l) (by omega)
    rw [Nat.cast_succ, Nat.add_succ]
    linarith
  -- END PROOF

end LeanLibrary.PetalEntry
