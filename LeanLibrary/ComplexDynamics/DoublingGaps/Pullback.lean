module

public import LeanLibrary.ComplexDynamics.DoublingGaps.Defs

public section

namespace LeanLibrary.DoublingGaps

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

theorem gap_pullback {S : Set ℂ} {A : ℂ → ℝ} (h : OrderedAngles S A)
    {u v w : ℂ} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hs : A (u^2) < A (v^2)) (ha : A u < A w)
    (hp : ∀ (x y : ℝ) (k : ℤ), 0 < x → x < Real.pi → 0 < y →
      y = 2*x + (k : ℝ)*(2*Real.pi) → 2*x ≤ y)
    (hn : ∀ (x y d : ℝ) (k : ℤ), x ≤ 0 → 0 < y → d-x < Real.pi →
      y = 2*x + (k : ℝ)*(2*Real.pi) → 2*d < y) :
    ∃ z ∈ S, A u < A z ∧ A z - A u < A (v^2) - A (u^2) := by
  -- BEGIN PROOF
  obtain ⟨k, hk⟩ := h.doubling u hu v hv
  by_cases huv : A u < A v
  · have hpos := sub_pos.mpr huv
    have hgap := hp _ _ k hpos (lt_of_abs_lt (h.diameter v hv u hu)) (sub_pos.mpr hs) hk
    exact ⟨v, hv, huv, by linarith⟩
  · have hgap := hn (A v - A u) (A (v ^ 2) - A (u ^ 2)) (A w - A u) k
      (sub_nonpos.mpr (le_of_not_gt huv)) (sub_pos.mpr hs)
      (by linarith [lt_of_abs_lt (h.diameter w hw v hv)]) hk
    exact ⟨w, hw, ha, by linarith⟩
  -- END PROOF

end LeanLibrary.DoublingGaps
