module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem external_neg {g : ℂ → ℂ} (he : ∀ z ∈ unitBall, g (-z) = g z)
    {z : ℂ} (hz : z ∈ puncturedBall) : externalPoint g (-z) = -externalPoint g z := by
  -- BEGIN PROOF
  simp only [externalPoint, he z hz.1, div_neg_eq_neg_div]
  -- END PROOF

end LeanLibrary.ExternalEscape
