module

public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Defs

public section

namespace LeanLibrary.MonotoneExpansion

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
open LeanLibrary.CyclicOrder

theorem no_small_growth {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d atTop (𝓝 0)) (hD : 1 < D)
    {N : ℕ} (he : ∀ n ≥ N, d (n+1) = D*d n) : d N = 0 := by
  -- BEGIN PROOF
  have hb (k : ℕ) : |d N| ≤ |d (N + k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, he (N + k) (Nat.le_add_right N k), abs_mul,
        abs_of_pos (zero_lt_one.trans hD)]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hD.le)
  have hlim : Tendsto (fun n => |d n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hd.abs
  have hevent : ∀ᶠ n in atTop, |d N| ≤ |d n| :=
    (eventually_ge_atTop N).mono fun n hn => by
      simpa only [Nat.add_sub_of_le hn] using hb (n - N)
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hevent) (abs_nonneg _))
  -- END PROOF

end LeanLibrary.MonotoneExpansion
