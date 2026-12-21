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

theorem equality_back {c x y : ℂ} {r ε : ℝ} (hx : x ∈ juliaBoundary c)
    (hi : ∀ z ∈ juliaBoundary c, ∀ w : ℂ,
      dist z w < r → quadraticMap c z = quadraticMap c w → z = w)
    (he : 2*ε < r) (hc : ∀ k : ℕ, dist ((quadraticMap c)^[k] x) ((quadraticMap c)^[k] y) ≤ 2*ε)
    (n : ℕ) (hn : (quadraticMap c)^[n] x = (quadraticMap c)^[n] y) : x = y := by
  -- BEGIN PROOF
  induction n with
  | zero => exact hn
  | succ n ih =>
      apply ih
      apply hi _ (boundary_iterate (boundary_julia c) n hx) _ ((hc n).trans_lt he)
      simpa only [Function.iterate_succ_apply'] using hn
  -- END PROOF

end LeanLibrary.ParabolicArcExclusion
