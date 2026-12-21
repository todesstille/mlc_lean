module

public import LeanLibrary.ComplexDynamics.InverseArc.Defs

public section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

theorem branch_comparison {H : ℂ → ℂ} {x y w : ℂ} (ha : AnalyticOnNhd ℂ H unitBall)
    (hi : InjOn H unitBall) (h0 : H 0 = x) (hy : y ∈ H '' closedBall (0 : ℂ) (1/2))
    (hw : w ∉ H '' unitBall)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), z ∈ unitBall ∧ omitFactor z ≤ 8) :
    dist y x ≤ 8 * dist w x := by
  -- BEGIN PROOF
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hzu, hcost⟩ := hb z hz
  have he := disk_omission ha hi hzu hw
  rw [h0] at he
  rw [dist_eq_norm, dist_eq_norm]
  exact he.trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
  -- END PROOF

end LeanLibrary.InverseArc
