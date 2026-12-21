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

theorem transport_maps {c : ℂ} {V : Set ℂ} {H g : ℂ → ℂ} (h : ExteriorChart c g)
    (hm : MapsTo (fun z => H (externalPoint g z)) V (outside c)) :
    MapsTo (transport g H) V puncturedBall ∧
      ∀ z ∈ V, externalPoint g (transport g H z) = H (externalPoint g z) := by
  -- BEGIN PROOF
  exact ⟨fun _ hz => coord_maps h (hm hz), fun _ hz => (inverse_on h).2 (hm hz)⟩
  -- END PROOF

end LeanLibrary.GermTransfer
