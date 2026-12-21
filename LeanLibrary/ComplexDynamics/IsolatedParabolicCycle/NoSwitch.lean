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

theorem no_switch {P : Set ℂ} {r δ : ℝ} {a z : ℂ} (hr : r < δ/2)
    (hg : ∀ x ∈ P, ∀ y ∈ P, dist x y < δ → x = y)
    (ha : a ∈ P) (hz : z ∈ isolatingUnion P r) (hn : z ∈ ball a (δ/2)) : z ∈ ball a r := by
  -- BEGIN PROOF
  unfold isolatingUnion at hz
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
  have hza := mem_ball.mp hn
  have hzb' := mem_ball.mp hzb
  have hab : dist a b < δ := by
    have htri := dist_triangle a z b
    rw [dist_comm a z] at htri
    linarith
  rwa [hg a ha b hb hab]
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
