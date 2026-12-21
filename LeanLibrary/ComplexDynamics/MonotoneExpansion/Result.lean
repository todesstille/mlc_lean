module

public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Monotone
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Difference
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Subtract
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Local
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Tail
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Growth
public import LeanLibrary.ComplexDynamics.MonotoneExpansion.Iterate

public section
noncomputable section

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

variable {a : ℕ → ℝ} {D : ℝ}

theorem monotone_expansion (hd : 1 < D) (hb : ∀ n, 0 ≤ a n ∧ a n < 2*Real.pi)
    (hm : Monotone a ∨ Antitone a) (hs : ∀ n, angularStep D (a n) (a (n+1))) :
    ∃ n, a (n+1) = a n := by
  obtain ⟨r,hr⟩ := bounded_order_limit hb hm
  have hl := differences_zero hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 (step_remainder D hl)
  have he : ∀ n ≥ N, differences a (n+1) = D * differences a n := by
    intro n hn
    exact small_step (step_sub (hs (n+1)) (hs n)) (hN n hn)
  exact ⟨N,sub_eq_zero.mp (no_small_growth hl hd he)⟩

end LeanLibrary.MonotoneExpansion
