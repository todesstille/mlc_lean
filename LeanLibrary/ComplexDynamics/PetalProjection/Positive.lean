module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem shift_nat {x y : ℂ} (hx : x.re ≤ 3/2) (hy : 1/2 < y.re)
    (he : ∃ j : ℤ, y = x + j) : ∃ m : ℕ, y = x + m := by
  -- BEGIN PROOF
  obtain ⟨j, hj⟩ := he
  have hre : y.re = x.re + (j : ℝ) := by
    simpa only [Complex.add_re, Complex.intCast_re] using congrArg Complex.re hj
  have hb : (-1 : ℝ) < (j : ℝ) := by linarith
  have hj' : (-1 : ℤ) < j := by exact_mod_cast hb
  have hn : 0 ≤ j := by omega
  refine ⟨j.toNat, ?_⟩
  have hcast : ((j.toNat : ℕ) : ℂ) = (j : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rwa [hcast]
  -- END PROOF

end LeanLibrary.PetalProjection
