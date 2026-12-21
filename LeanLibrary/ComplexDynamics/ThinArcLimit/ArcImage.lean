module

public import LeanLibrary.ComplexDynamics.ThinArcLimit.Defs

public section

namespace LeanLibrary.ThinArcLimit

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

theorem eventual_thin {c x y : ℂ} {ε R : ℝ} {S : ℕ → Set ℂ} {b d : ℕ → ℂ}
    (h : ThinArcs c x y ε S b d) (he : 8*ε < R) (k : ℕ) :
    ∀ᶠ i in atTop, thinImage c (b i) k (R/2) (S i) := by
  -- BEGIN PROOF
  exact (h.narrow k).mono fun i hi z hz =>
    (hi z hz (b i) (h.left i)).trans_lt (by linarith)
  -- END PROOF

end LeanLibrary.ThinArcLimit
