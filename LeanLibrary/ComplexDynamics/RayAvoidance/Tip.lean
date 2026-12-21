module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Defs

public section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

theorem end_clearance {u c x : ℂ} {K : Set ℂ} (hk : IsCompact K) (hn : Disjoint K (endTrace c u x)) :
    ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ Kᶜ := by
  -- BEGIN PROOF
  have hx : x ∈ Kᶜ := fun h => Set.disjoint_left.mp hn h (mem_insert _ _)
  exact Metric.isOpen_iff.mp hk.isClosed.isOpen_compl x hx
  -- END PROOF

end LeanLibrary.RayAvoidance
