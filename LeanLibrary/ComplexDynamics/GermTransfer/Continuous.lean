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

theorem transport_continuous {c : ℂ} {U V : Set ℂ} {H g : ℂ → ℂ}
    (h : ExteriorChart c g) (p : GermData c U H)
    (hv : V ⊆ puncturedBall) (hu : MapsTo (externalPoint g) V U)
    (hm : MapsTo (fun z => H (externalPoint g z)) V (outside c)) :
    ContinuousOn (transport g H) V := by
  -- BEGIN PROOF
  have hx := (analytic_external h.toExternalSeries).continuousOn.mono hv
  have hh : ContinuousOn (fun z ↦ H (externalPoint g z)) V := p.continuous.comp hx hu
  exact (coord_analytic h).continuousOn.comp hh hm
  -- END PROOF

end LeanLibrary.GermTransfer
