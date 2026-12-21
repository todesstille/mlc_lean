module

public import LeanLibrary.ComplexDynamics.PortraitCarries.Integral
public import LeanLibrary.ComplexDynamics.PortraitCarries.Spread
public import LeanLibrary.ComplexDynamics.PortraitCarries.Total
public import LeanLibrary.ComplexDynamics.PortraitCarries.Positive
public import LeanLibrary.ComplexDynamics.PortraitCarries.Small
public import LeanLibrary.ComplexDynamics.PortraitCarries.Binary
public import LeanLibrary.ComplexDynamics.PortraitCarries.Unique
public import LeanLibrary.ComplexDynamics.PortraitCarries.Count

public section
noncomputable section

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

variable {p : ℕ} {u : ℂ} {α : ℝ} {r : ℕ → ℝ}

theorem portrait_carries (h : PhaseCycle r p u α) (hl : 0 < (p:ℝ)*α)
    (hh : (p:ℝ)*α < p) : BinaryCarries r p (p*α) := by
  have he := (carry_total h.closes).trans h.total
  exact ⟨fun i _ => two_digits (carry_integral h) (carry_spread h.diameter)
    (some_positive (he.symm ▸ hl)) (some_below_one (he.symm ▸ hh)) i,he⟩

theorem single_carry (hp : 1 < p) (h : PhaseCycle r p u (1/p)) :
    ∃ j < p, carry r j = 1 ∧ ∀ i < p, i ≠ j → carry r i = 0 := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp
  have ht : (p:ℝ)*(1/(p:ℝ)) = 1 := by
    have hn : (p:ℝ) ≠ 0 := by linarith
    field_simp
  have hb := portrait_carries h (by rw [ht]; exact zero_lt_one) (by rwa [ht])
  rw [ht] at hb
  exact single_digit hb

end LeanLibrary.PortraitCarries
