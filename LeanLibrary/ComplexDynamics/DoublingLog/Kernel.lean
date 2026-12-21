module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar

theorem constant_log {S : Set ℂ} {f : ℂ → ℂ} (hs : IsConnected S)
    (hc : ContinuousOn f S) (he : ∀ z ∈ S, Complex.exp (f z) = 1) :
    ∃ b : ℂ, Complex.exp b = 1 ∧ ∀ z ∈ S, f z = b := by
  -- BEGIN PROOF
  obtain ⟨w, hw⟩ := hs.nonempty
  refine ⟨f w, he w hw, fun z hz ↦ ?_⟩
  exact Complex.isCoveringMap_exp.constOn_of_comp hs.isPreconnected hc
    (fun u hu v hv ↦ Subtype.ext ((he u hu).trans (he v hv).symm)) hz hw
  -- END PROOF

end LeanLibrary.DoublingLog
