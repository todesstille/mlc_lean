module

public import LeanLibrary.ComplexDynamics.CyclicOrder.Defs

public section

namespace LeanLibrary.CyclicOrder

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
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait

theorem offset_double {A : ℂ → ℝ} {S : Set ℂ} (h : OrderedAngles S A)
    (hm : MapsTo (fun z : ℂ => z^2) S S) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S)
    (hc : ∀ x y : ℝ, |x| < 2*Real.pi → |y| < 2*Real.pi →
      (∃ k : ℤ, y = x + (k : ℝ)*(2*Real.pi)) → wrapAngle y = wrapAngle x) :
    offset A (u^2) (v^2) = wrapAngle (2 * (A v - A u)) := by
  -- BEGIN PROOF
  unfold offset
  apply hc
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_lt_mul_of_pos_left (h.diameter v hv u hu) (by norm_num)
  · exact (h.diameter (v ^ 2) (hm hv) (u ^ 2) (hm hu)).trans (by linarith [Real.pi_pos])
  · exact h.doubling u hu v hv
  -- END PROOF

end LeanLibrary.CyclicOrder
