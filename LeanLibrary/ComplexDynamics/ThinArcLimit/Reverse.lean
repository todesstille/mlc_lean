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

theorem thin_reverse {c x y : ℂ} {ε : ℝ} {S : ℕ → Set ℂ} {b d : ℕ → ℂ}
    (h : ThinArcs c x y ε S b d) : ThinArcs c y x ε S d b := by
  -- BEGIN PROOF
  exact ⟨h.positive, h.finish, h.start, by rw [dist_comm]; exact h.gap,
    h.connected, h.right, h.left, h.right_limit, h.left_limit, h.narrow⟩
  -- END PROOF

end LeanLibrary.ThinArcLimit
