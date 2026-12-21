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

theorem constant_on_subtype {P : ℂ → Prop} {S : Set ℂ} (hs : IsPreconnected S)
    (ho : IsClopen {c : S | P c.val}) {c d : ℂ} (hc : c ∈ S) (hd : d ∈ S) :
    P c ↔ P d := by
  -- BEGIN PROOF
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  change (⟨c, hc⟩ : S) ∈ {z : S | P z.val} ↔ (⟨d, hd⟩ : S) ∈ {z : S | P z.val}
  rcases isClopen_iff.mp ho with he | he
  · simp only [he, mem_empty_iff_false]
  · simp only [he, mem_univ]
  -- END PROOF

end LeanLibrary.ConstantPortrait
