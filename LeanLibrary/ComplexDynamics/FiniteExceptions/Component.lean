module

public import LeanLibrary.ComplexDynamics.FiniteExceptions.Defs

public section

namespace LeanLibrary.FiniteExceptions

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
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents

theorem component_center {p : ℕ} {S : Set ℂ} (h : IsComponent p S) :
    ∃ a ∈ centerFiber p, region p a.val = S := by
  -- BEGIN PROOF
  have hp := MilnorUniformization.positive h
  obtain ⟨b, hb, rfl⟩ := h
  have hz : (0 : ℂ) ∈ disk := by simp [disk]
  obtain ⟨a, ha, ha0⟩ := (component_bijection hp hb).surjOn hz
  have hal : a ∈ locus p := connectedComponentIn_subset (locus p) b ha
  exact ⟨⟨a, hal⟩, ha0, (connectedComponentIn_eq ha).symm⟩
  -- END PROOF

end LeanLibrary.FiniteExceptions
