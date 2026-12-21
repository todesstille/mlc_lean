module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem chain_locally_bounded {c : ℂ} {F : ℕ → ℂ → ℂ} (h : RootChain c F) :
    TauCeti.IsLocallyBoundedOn F unitBall := by
  -- BEGIN PROOF
  exact TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ ↦ ⟨4, fun n z hz ↦ (h.valid n).bounded z (hK hz)⟩)
  -- END PROOF

end LeanLibrary.ExternalSeries
