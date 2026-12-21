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

theorem barrier_contradiction {f : ℂ → ℂ} {γ : ℝ → ℂ} {x : ℂ} {b D r : ℝ}
    (hf : barrier f x r) (he : follows f γ D)
    (hb : 0 < b) (hs : γ b ∈ sphere x r) (hi : γ (D*b) ∈ ball x r) : False := by
  -- BEGIN PROOF
  have hout := hf _ hs
  rw [he b hb] at hout
  exact hout.not_gt (mem_ball.mp hi)
  -- END PROOF

end LeanLibrary.RayBarrier
