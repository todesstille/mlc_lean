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

theorem physical_maps {c : ℂ} {U V : Set ℂ} {H g : ℂ → ℂ}
    (h : ExteriorChart c g) (p : GermData c U H)
    (hv : V ⊆ puncturedBall) (hu : MapsTo (externalPoint g) V U) :
    MapsTo (fun z => H (externalPoint g z)) V (outside c) := by
  -- BEGIN PROOF
  exact fun z hz => p.preserves ⟨hu hz, external_maps h.toExternalSeries (hv hz)⟩
  -- END PROOF

end LeanLibrary.GermTransfer
