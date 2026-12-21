module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem boettcher_equation {c z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall) :
    quadraticMap c (externalPoint g z) = externalPoint g (z^2) := by
  -- BEGIN PROOF
  exact external_equation (F := g) (G := g) hz.2 (h.equation z hz.1)
  -- END PROOF

end LeanLibrary.ExternalSeries
