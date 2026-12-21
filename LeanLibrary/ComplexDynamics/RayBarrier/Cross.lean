module

public import LeanLibrary.ComplexDynamics.RayBarrier.Defs

public section

namespace LeanLibrary.RayBarrier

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

theorem cross_sphere {γ : ℝ → ℂ} {x : ℂ} {t s r : ℝ} (hc : ContinuousOn γ (Ioi 0))
    (ht : 0 < t) (hs : t ≤ s) (ho : γ t ∉ ball x r) (hi : γ s ∈ ball x r) :
    ∃ b ∈ Icc t s, γ b ∈ sphere x r := by
  -- BEGIN PROOF
  have hd : ContinuousOn (fun a => dist (γ a) x) (Icc t s) :=
    (continuous_id.dist (continuous_const : Continuous (fun _ : ℂ => x))).comp_continuousOn
      (hc.mono fun _ ha => ht.trans_le ha.1)
  have hr : r ∈ Icc (dist (γ s) x) (dist (γ t) x) :=
    ⟨(mem_ball.mp hi).le, le_of_not_gt fun h => ho (mem_ball.mpr h)⟩
  obtain ⟨b, hb, he⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs) hd hr
  exact ⟨b, hb, mem_sphere.mpr he⟩
  -- END PROOF

end LeanLibrary.RayBarrier
