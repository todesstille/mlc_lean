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

theorem thin_tolerance {R δ r : ℝ} (hr : 0 < R) (hd : 0 < δ) (hg : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε < η, 8*ε < R ∧ 2*ε < δ ∧ 2*ε < r := by
  -- BEGIN PROOF
  refine ⟨min (R / 8) (min (δ / 2) (r / 2)), by positivity, ?_⟩
  intro ε hε
  simp only [lt_min_iff] at hε
  exact ⟨by linarith [hε.1], by linarith [hε.2.1], by linarith [hε.2.2]⟩
  -- END PROOF

end LeanLibrary.ParabolicArcExclusion
