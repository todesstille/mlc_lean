module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Defs

public section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

theorem descend_preimage {c w : ℂ} {S : Set ℂ} (hp : ∀ x : ℂ, quadraticMap c x ∈ S → x ∈ S)
    {n : ℕ} (hn : (quadraticMap c)^[n] w ∈ S) : w ∈ S := by
  -- BEGIN PROOF
  induction n with
  | zero => exact hn
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn
    exact ih (hp _ hn)
  -- END PROOF

end LeanLibrary.ExternalUniformization
