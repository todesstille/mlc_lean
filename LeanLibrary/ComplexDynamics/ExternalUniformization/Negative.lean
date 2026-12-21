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

theorem negative_domain {z : ℂ} (hz : z ∈ puncturedBall) : -z ∈ puncturedBall := by
  -- BEGIN PROOF
  exact ⟨neg_unit.mpr hz.1, neg_ne_zero.mpr hz.2⟩
  -- END PROOF

end LeanLibrary.ExternalUniformization
