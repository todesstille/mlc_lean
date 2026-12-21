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

theorem signed_interval {p : ℕ} (hp : 1 < p) (i : ℕ) (hi : i < p) :
    0 < (2:ℝ)^i * firstAngle p ∧ (2:ℝ)^i * firstAngle p < 1 := by
  -- BEGIN PROOF
  refine ⟨mul_pos (by positivity) (angle_bounds hp).1, ?_⟩
  have hn : (2 : ℝ) ≤ 2 ^ (p - 1) := dyadic_scale (by omega)
  have he : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  have hle : (2 : ℝ)^i ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < (2 : ℝ)^p - 1 := by rw [he]; linarith
  rw [firstAngle, ← mul_div_assoc, mul_one]
  apply (div_lt_iff₀ hpos).mpr
  rw [one_mul, he]
  linarith
  -- END PROOF

end LeanLibrary.SignedRayPortrait
