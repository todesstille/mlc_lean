module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Defs

public section

namespace LeanLibrary.CanonicalRays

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
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability

theorem joint_continuous {f : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}
    (hs : ∀ x ∈ S, ∀ p : ℕ → ℂ × ℂ, (∀ n, p n ∈ S) → Tendsto p atTop (𝓝 x) →
      Tendsto (f ∘ p) atTop (𝓝 (f x))) :
    ContinuousOn f S := by
  -- BEGIN PROOF
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro p x hp
  exact hs x x.property (fun n ↦ (p n).val) (fun n ↦ (p n).property)
    (continuous_subtype_val.continuousAt.tendsto.comp hp)
  -- END PROOF

end LeanLibrary.CanonicalRays
