module

public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Defs

public section

namespace LeanLibrary.ParabolicArcExclusion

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
open LeanLibrary.InverseArc
open LeanLibrary.ThinArcLimit

theorem equality_late {f : ℂ → ℂ} {x y : ℂ} {P : Set ℂ} {δ ε : ℝ}
    (hg : ∀ a ∈ P, ∀ b ∈ P, dist a b < δ → a = b) (he : 2*ε < δ)
    (hc : ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ 2*ε)
    (hx : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ P) (hy : ∀ᶠ n : ℕ in atTop, f^[n] y ∈ P) :
    ∃ n : ℕ, f^[n] x = f^[n] y := by
  -- BEGIN PROOF
  obtain ⟨n, hx', hy'⟩ := (hx.and hy).exists
  exact ⟨n, hg _ hx' _ hy' ((hc n).trans_lt he)⟩
  -- END PROOF

end LeanLibrary.ParabolicArcExclusion
