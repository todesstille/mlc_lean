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

theorem branch_window {H : ℂ → ℂ} {c x : ℂ} {n : ℕ} {R : ℝ} {S : Set ℂ}
    (h : DiskInverse c x n R H) (hx : x ∈ S) (ht : thinImage c x n R S)
    (hi : ∀ z ∈ unitBall, dist ((quadraticMap c)^[n] (H z)) ((quadraticMap c)^[n] x) < R/2 →
      z ∈ closedBall (0 : ℂ) (1/2)) :
    (S ∩ (H '' unitBall)).Nonempty ∧ S ∩ (H '' unitBall) ⊆ H '' closedBall (0 : ℂ) (1/2) := by
  -- BEGIN PROOF
  have hzero : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  refine ⟨⟨x, hx, 0, hzero, h.value⟩, ?_⟩
  rintro y ⟨hy, z, hz, rfl⟩
  exact ⟨z, hi z hz (ht (H z) hy), rfl⟩
  -- END PROOF

end LeanLibrary.InverseArc
