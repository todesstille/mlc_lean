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

theorem probe_at_index {c x : ℂ} {R : ℝ} {b : ℕ → ℂ} (ht : Tendsto b atTop (𝓝 x))
    {w : ℂ} {k : ℕ} (hr : 0 < R)
    (hd : R < dist ((quadraticMap c)^[k] w) ((quadraticMap c)^[k] x)) :
    ∀ᶠ i in atTop, dist ((quadraticMap c)^[k] (b i)) ((quadraticMap c)^[k] x) < R/2 ∧
      R/2 ≤ dist ((quadraticMap c)^[k] w) ((quadraticMap c)^[k] (b i)) := by
  -- BEGIN PROOF
  have hc := ((differentiable_quadraticMap c).continuous.iterate k).continuousAt (x := x)
  have he := (Metric.tendsto_nhds.mp (hc.tendsto.comp ht)) (R / 2) (half_pos hr)
  filter_upwards [he] with i hi
  refine ⟨hi, ?_⟩
  have ht' := dist_triangle ((quadraticMap c)^[k] w) ((quadraticMap c)^[k] (b i))
    ((quadraticMap c)^[k] x)
  dsimp only [Function.comp_apply] at hi
  linarith
  -- END PROOF

end LeanLibrary.ThinArcLimit
