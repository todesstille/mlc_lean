module

public import LeanLibrary.ComplexDynamics.RayQuadrant.Defs

public section

namespace LeanLibrary.RayQuadrant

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

theorem real_disk {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : (s : ℂ) ∈ unitBall := by
  -- BEGIN PROOF
  apply mem_ball_zero_iff.mpr
  simpa only [Complex.norm_real, Real.norm_of_nonneg hs.1] using hs.2
  -- END PROOF

end LeanLibrary.RayQuadrant
