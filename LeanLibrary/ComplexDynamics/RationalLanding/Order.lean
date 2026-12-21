module

public import LeanLibrary.ComplexDynamics.RationalLanding.Defs

public section

namespace LeanLibrary.RationalLanding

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

theorem rational_order (q : ℚ) (hd : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ))
    (hi : direction (q.num : ℝ) = 1) : IsOfFinOrder (direction (q : ℝ)) := by
  -- BEGIN PROOF
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, ?_⟩
  rw [← direction_mul, hd, hi]
  -- END PROOF

end LeanLibrary.RationalLanding
