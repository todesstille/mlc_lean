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

theorem small_square {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : s^2 ∈ Ioo (0 : ℝ) 1 := by
  -- BEGIN PROOF
  refine ⟨pow_pos hs.1 2, ?_⟩
  rw [pow_two]
  exact ((mul_lt_mul_of_pos_left hs.2 hs.1).trans_le (by simpa using hs.2.le))
  -- END PROOF

end LeanLibrary.RayQuadrant
