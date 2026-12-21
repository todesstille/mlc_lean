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

theorem descend_above {c w : ℂ} {S : Set ℂ} (hw : w ∈ aboveCritical c)
    (hf : MapsTo (quadraticMap c) (aboveCritical c) (aboveCritical c))
    (hb : ∀ x ∈ aboveCritical c, quadraticMap c x ∈ S → x ∈ S)
    (hn : ∃ n : ℕ, (quadraticMap c)^[n] w ∈ S) : w ∈ S := by
  -- BEGIN PROOF
  obtain ⟨n, hn⟩ := hn
  induction n with
  | zero => exact hn
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at hn
      exact ih (hb _ (hf.iterate n hw) hn)
  -- END PROOF

end LeanLibrary.HighUniformization
