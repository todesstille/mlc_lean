module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Defs

public section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

theorem common_radius {c : ℂ} {m : ℕ} {P : Set ℂ} {δ : ℝ} (hp : P.Finite) (hd : 0 < δ)
    (hi : ∀ a ∈ P, ∀ᶠ r in 𝓝[>] (0:ℝ), trappedAt c a m r ∧
      MapsTo ((quadraticMap c)^[m]) (ball a r) (ball a (δ/2))) :
    ∃ r : ℝ, 0 < r ∧ r < δ/2 ∧ ∀ a ∈ P, trappedAt c a m r ∧
      MapsTo ((quadraticMap c)^[m]) (ball a r) (ball a (δ/2)) := by
  -- BEGIN PROOF
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (δ / 2) :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨_, half_pos hd, fun _ h => h⟩
  obtain ⟨r, hr', ha⟩ := (hr.and ((eventually_all_finite hp).mpr hi)).exists
  exact ⟨r, hr'.1, hr'.2, ha⟩
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
