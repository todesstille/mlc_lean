module

public import LeanLibrary.ComplexDynamics.BlockRotation.Defs

public section

namespace LeanLibrary.BlockRotation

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
open LeanLibrary.MonotoneExpansion
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison
open LeanLibrary.FundamentalRayArc
open LeanLibrary.ParabolicRayArc
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum LeanLibrary.PrimaryWake LeanLibrary.RepellingOrbitTips
open LeanLibrary.MovingDiskLog
open LeanLibrary.MovingRayTurn
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.OrbitTurnSum

theorem block_product {g : ℂ → ℂ} {c x u : ℂ}
    (he : ∀ i, Complex.exp (termTip g c x u i) =
      (2*((quadraticMap c)^[i] x))*squareIter i u)
    (hd : ∀ i n, deriv ((quadraticMap c)^[n+1]) ((quadraticMap c)^[i] x) =
      (2*((quadraticMap c)^[i+n] x))*deriv ((quadraticMap c)^[n]) ((quadraticMap c)^[i] x))
    (i n : ℕ) :
    Complex.exp (blockLog g c x u i n) * squareIter i u =
      deriv ((quadraticMap c)^[n]) ((quadraticMap c)^[i] x) * squareIter (i+n) u := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [blockLog]
  | succ n ih =>
    have hlog : blockLog g c x u i (n + 1) =
        blockLog g c x u i n + termTip g c x u (i + n) :=
      Finset.sum_range_succ _ _
    rw [hlog, Complex.exp_add, he (i + n), hd i n,
      show i + n.succ = (i + n) + 1 by omega, square_succ]
    calc
      _ = (2 * (quadraticMap c)^[i + n] x) *
          ((Complex.exp (blockLog g c x u i n) * squareIter i u) * squareIter (i + n) u) := by
        ring
      _ = _ := by rw [ih]; ring
  -- END PROOF

end LeanLibrary.BlockRotation
