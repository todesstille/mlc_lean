module

public import LeanLibrary.ComplexDynamics.RayLogCocycle.Defs

public section

namespace LeanLibrary.RayLogCocycle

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

theorem increment_exp {g B : ℂ → ℂ} {x z : ℂ} (h : diskLog g x B) (hz : z ∈ unitBall)
    (hf : numerator g x (z^2) = numerator g x z * numerator g (-x) z) (hg : g 0 = 1) :
    Complex.exp (logIncrement B z) = numerator g (-x) z := by
  -- BEGIN PROOF
  by_cases h0 : z = 0
  · subst z
    simp [logIncrement, numerator, hg]
  · have hp : z ∈ puncturedBall := ⟨hz, fun he => h0 (mem_singleton_iff.mp he)⟩
    have hp2 := punctured_square hp
    have he : Complex.exp (B z) = numerator g x z :=
      (h.2 z hp).trans (numerator_eq hp g x).symm
    have he2 : Complex.exp (B (z^2)) = numerator g x (z^2) :=
      (h.2 _ hp2).trans (numerator_eq hp2 g x).symm
    have hn : numerator g x z ≠ 0 := he ▸ Complex.exp_ne_zero (B z)
    rw [logIncrement, Complex.exp_sub, he2, he, hf, mul_div_cancel_left₀ _ hn]
  -- END PROOF

end LeanLibrary.RayLogCocycle
