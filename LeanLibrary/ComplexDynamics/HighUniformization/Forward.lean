module

public import LeanLibrary.ComplexDynamics.HighUniformization.Defs

public section

namespace LeanLibrary.HighUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity

theorem above_forward {c w : ℂ} (hw : w ∈ aboveCritical c) :
    quadraticMap c w ∈ aboveCritical c ∧ parameterHeight c < potential c (quadraticMap c w) := by
  -- BEGIN PROOF
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  have h₀ : 0 ≤ potential c 0 := Polynomial.dynamicalGreen_nonneg hd 0
  have he : potential c (quadraticMap c w) = 2 * potential c w := by
    simpa only [Function.iterate_one, pow_one] using quadratic_height c w 1
  change potential c 0 < potential c w at hw
  change potential c 0 < potential c (quadraticMap c w) ∧
    parameterHeight c < potential c (quadraticMap c w)
  rw [he, (critical_height c).1]
  exact ⟨by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.HighUniformization
