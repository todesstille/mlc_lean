module

public import LeanLibrary.ComplexDynamics.ConstantPortrait.Defs

public section

namespace LeanLibrary.ConstantPortrait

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
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions

theorem local_on_subtype {P : ℂ → Prop} {S : Set ℂ}
    (hl : ∀ c ∈ S, ∀ᶠ d in 𝓝[S] c, P c ↔ P d) :
    ∀ c : S, ∀ᶠ d in 𝓝 c, P c.val ↔ P d.val := by
  -- BEGIN PROOF
  intro c
  have ht : Tendsto (Subtype.val : S → ℂ) (𝓝 c) (𝓝[S] c.val) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousAt, Eventually.of_forall Subtype.property⟩
  exact ht.eventually (hl c.val c.property)
  -- END PROOF

end LeanLibrary.ConstantPortrait
