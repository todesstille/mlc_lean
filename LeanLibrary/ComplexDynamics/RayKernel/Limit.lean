module

public import LeanLibrary.ComplexDynamics.RayKernel.Defs

public section

namespace LeanLibrary.RayKernel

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

theorem kernel_limit {g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0) (hn : g 0 = 1)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ),
      ‖diffKernel p.1 p.2 (g p.1) (g p.2) - g p.1‖ ≤ ‖p.1‖ * C) :
    Tendsto (fun p : ℂ × ℂ => diffKernel p.1 p.2 (g p.1) (g p.2))
      (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 1) := by
  -- BEGIN PROOF
  have hf : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 ((0, 0) : ℂ × ℂ)) (𝓝 0) :=
    continuousAt_fst.tendsto
  have hb' : Tendsto (fun p : ℂ × ℂ => ‖p.1‖ * C) (𝓝 ((0, 0) : ℂ × ℂ)) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hf.norm.mul_const C
  have hd := squeeze_zero_norm' hb hb'
  have hg := ha.continuousAt.tendsto.comp hf
  rw [hn] at hg
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hd.add hg
  -- END PROOF

end LeanLibrary.RayKernel
