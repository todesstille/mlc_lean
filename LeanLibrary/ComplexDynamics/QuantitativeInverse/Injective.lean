module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem secant_injective {v : ℂ → ℂ} {r : ℝ} (hs : Secants v r) :
    InjOn v (closedBall (0 : ℂ) r) := by
  -- BEGIN PROOF
  intro x hx y hy he
  have hl := (hs x hx y hy).1
  rw [he, sub_self, norm_zero] at hl
  have hz : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  -- END PROOF

end LeanLibrary.QuantitativeInverse
