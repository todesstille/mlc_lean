module

public import LeanLibrary.ComplexDynamics.SignedRayPortrait.Defs

public section

namespace LeanLibrary.SignedRayPortrait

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
open LeanLibrary.ParabolicAngleSum
open LeanLibrary.LiftedPortrait
open LeanLibrary.PortraitCarries
open LeanLibrary.UnitFractionOrbit

theorem negate_phase {p : ℕ} {u : ℂ} {r : ℕ → ℝ} {α : ℝ} (h : PhaseCycle r p u (-α)) :
    PhaseCycle (fun i => -r i) p u⁻¹ α := by
  -- BEGIN PROOF
  have hneg (y : ℝ) : direction (-y) = (direction y)⁻¹ := by
    simp only [direction, Complex.ofReal_neg, neg_neg, neg_mul, Complex.exp_neg, inv_inv]
  refine ⟨?_, ?_, ?_, congrArg Neg.neg h.closes⟩
  · intro i
    rw [hneg, h.phase, squareIter, squareIter, inv_pow]
  · intro i j
    change |(-r i) - (-r j)| < 1 / 2
    rw [show -r i - -r j = -(r i - r j) by ring, abs_neg]
    exact h.diameter i j
  · change (∑ i ∈ Finset.range p, -r i) = p * α
    rw [Finset.sum_neg_distrib, h.total, mul_neg, neg_neg]
  -- END PROOF

end LeanLibrary.SignedRayPortrait
