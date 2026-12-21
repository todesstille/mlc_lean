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

theorem scale_crossing {D t s b : ℝ} {n : ℕ} (hd : 1 < D) (ht : 0 < t) (hb : b ∈ Icc t s)
    (hn : s ≤ D^(n+1)*t) :
    0 < b ∧ 0 < D*b ∧ D*b ≤ D*s ∧ s ≤ D^n * (D*b) := by
  -- BEGIN PROOF
  have hD : 0 < D := by linarith
  have hb' := ht.trans_le hb.1
  refine ⟨hb', mul_pos hD hb', mul_le_mul_of_nonneg_left hb.2 hD.le, ?_⟩
  rw [pow_succ, mul_assoc] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.1 hD.le) (by positivity))
  -- END PROOF

end LeanLibrary.RayBarrier
