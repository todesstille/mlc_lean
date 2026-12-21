module

public import LeanLibrary.ComplexDynamics.MarkedStraightening.Defs

public section

namespace LeanLibrary.MarkedStraightening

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
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity
open LeanLibrary.PositiveOrientation

theorem joint_domain {p : ℂ → ℂ} {K : Set ℂ} {c : ℂ} {F G : ℂ ≃ₜ ℂ}
    (hF : Straightens p K c F) (hG : Straightens p K c G) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ ∀ z ∈ U,
      F (p z) = quadraticMap c (F z) ∧ G (p z) = quadraticMap c (G z) := by
  -- BEGIN PROOF
  obtain ⟨U, hu, hKU, hfu⟩ := hF.conjugates
  obtain ⟨V, hv, hKV, hgv⟩ := hG.conjugates
  exact ⟨U ∩ V, hu.inter hv, fun _ hz ↦ ⟨hKU hz, hKV hz⟩,
    fun z hz ↦ ⟨hfu z hz.1, hgv z hz.2⟩⟩
  -- END PROOF

end LeanLibrary.MarkedStraightening
