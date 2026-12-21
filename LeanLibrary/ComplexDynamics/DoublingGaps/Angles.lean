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

theorem doubling_relation {a b u v L M : ℂ} (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hL : Complex.exp L = a*v) (hM : Complex.exp M = a*u)
    (hf : Complex.exp b = (a*v^2)/(a*u^2)) :
    ∃ k : ℤ, b.im = 2*(L.im-M.im) + (k : ℝ)*(2*Real.pi) := by
  -- BEGIN PROOF
  have he : Complex.exp (b - 2 * (L - M)) = 1 := by
    rw [Complex.exp_sub, two_mul, Complex.exp_add, Complex.exp_sub, hL, hM, hf]
    field_simp [ha, hu, hv]
    all_goals ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at hi
  linarith
  -- END PROOF

end LeanLibrary.DoublingGaps
