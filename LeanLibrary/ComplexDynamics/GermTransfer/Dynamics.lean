module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

namespace LeanLibrary.GermTransfer

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm

theorem transport_squares {c z : ℂ} {U : Set ℂ} {H g : ℂ → ℂ}
    (h : ExteriorChart c g) (p : GermData c U H) (hz : z ∈ puncturedBall)
    (hu : externalPoint g z ∈ U) :
    transport g H (z^2) = transport g H z ^ 2 := by
  -- BEGIN PROOF
  have hw : H (externalPoint g z) ∈ outside c := p.preserves ⟨hu, h.bijective.mapsTo hz⟩
  unfold transport
  rw [← boettcher_equation h.toExternalSeries hz, p.commutes _ hu, coord_equation h hw]
  -- END PROOF

end LeanLibrary.GermTransfer
