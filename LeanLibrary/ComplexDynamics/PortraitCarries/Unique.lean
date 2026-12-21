module

public import LeanLibrary.ComplexDynamics.PortraitCarries.Defs

public section

namespace LeanLibrary.PortraitCarries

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

theorem single_digit {p : ℕ} {r : ℕ → ℝ} (h : BinaryCarries r p 1) :
    ∃ j < p, carry r j = 1 ∧ ∀ i < p, i ≠ j → carry r i = 0 := by
  -- BEGIN PROOF
  have hex : ∃ j < p, 0 < carry r j := by
    by_contra! hn
    have hsum : ∑ i ∈ Finset.range p, carry r i ≤ 0 :=
      Finset.sum_nonpos fun i hi => hn i (Finset.mem_range.mp hi)
    rw [h.total] at hsum
    exact one_pos.not_ge hsum
  obtain ⟨j, hj, hjpos⟩ := hex
  have hj1 : carry r j = 1 := (h.binary j hj).resolve_left hjpos.ne'
  have he := Finset.add_sum_erase (Finset.range p) (carry r) (Finset.mem_range.mpr hj)
  rw [h.total, hj1] at he
  have hzero : ∑ i ∈ (Finset.range p).erase j, carry r i = 0 := by linarith
  have hn : ∀ i ∈ (Finset.range p).erase j, 0 ≤ carry r i := by
    intro i hi
    rcases h.binary i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) with hi' | hi'
    · exact hi'.ge
    · exact hi'.ge.trans' zero_le_one
  refine ⟨j, hj, hj1, fun i hi hij => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero i
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩)
  -- END PROOF

end LeanLibrary.PortraitCarries
