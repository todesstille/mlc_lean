module

public import LeanLibrary.ComplexDynamics.MovingRayTurn.Defs

public section

namespace LeanLibrary.MovingRayTurn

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

theorem moving_boundary {F : ℂ → ℂ} {u : ℂ} {L : unitInterval → ℂ} (hc : Continuous L)
    (he : ∀ s : unitInterval, s < 1 → L s = F (radiusArg u s)) :
    Tendsto (fun t => F (radiusPoint u t)) (𝓝[>] (0:ℝ)) (𝓝 (L 1)) := by
  -- BEGIN PROOF
  have hs (t : ℝ) : min 1 (Real.exp (-t)) ∈ unitInterval :=
    ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩
  let s (t : ℝ) : unitInterval := ⟨min 1 (Real.exp (-t)), hs t⟩
  have hsc : Continuous s :=
    (continuous_const.min (Real.continuous_exp.comp continuous_neg)).subtype_mk hs
  have h0 : s 0 = 1 := by
    apply Subtype.ext
    change min 1 (Real.exp (-(0 : ℝ))) = 1
    simp
  have ht := (hc.comp hsc).tendsto (0 : ℝ)
  change Tendsto (fun t => L (s t)) (𝓝 (0 : ℝ)) (𝓝 (L (s 0))) at ht
  rw [h0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht'
  have hex : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht')
  have hv : (s t).val = Real.exp (-t) := min_eq_right hex.le
  have hlt : s t < 1 := hv.trans_lt hex
  rw [he _ hlt, radiusArg, hv, radiusPoint, mul_comm]
  -- END PROOF

end LeanLibrary.MovingRayTurn
