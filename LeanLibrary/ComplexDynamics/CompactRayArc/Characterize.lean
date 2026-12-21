module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Defs

public section

namespace LeanLibrary.CompactRayArc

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

theorem good_iff {u c : ℂ} {S : Set ℝ} {V : Set ℂ} (hc : c ∈ mandelbrotSet) :
    c ∉ badParameters u S V ↔ ∀ t ∈ S, dynRay (seriesAt c) u t ∈ V := by
  -- BEGIN PROOF
  constructor
  · intro hn t ht
    by_contra hv
    exact hn ⟨(c, rayAt u (c, t)), ⟨⟨(c, t), ⟨hc, ht⟩, rfl⟩, hv⟩, rfl⟩
  · intro hg
    rintro ⟨q, ⟨⟨⟨b, t⟩, hbt, rfl⟩, hq⟩, hb⟩
    change b = c at hb
    subst b
    exact hq (hg t hbt.2)
  -- END PROOF

end LeanLibrary.CompactRayArc
