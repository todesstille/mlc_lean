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

theorem probe_impossible {c x y w : ℂ} {ε : ℝ} {S : ℕ → Set ℂ} {b d : ℕ → ℂ}
    (h : ThinArcs c x y ε S b d) (hw : dist w x < ε/16)
    (hi : ∀ᶠ i in atTop, dist (d i) (b i) ≤ 8 * dist w (b i)) : False := by
  -- BEGIN PROOF
  have hs : Tendsto (fun i => dist w (b i)) atTop (𝓝 (dist w x)) :=
    tendsto_const_nhds.dist h.left_limit
  have he := le_of_tendsto_of_tendsto (h.right_limit.dist h.left_limit) (hs.const_mul 8) hi
  rw [dist_comm y x] at he
  linarith [h.gap, h.positive]
  -- END PROOF

end LeanLibrary.ThinArcLimit
