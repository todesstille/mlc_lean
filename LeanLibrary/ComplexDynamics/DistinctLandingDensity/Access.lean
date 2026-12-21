module

public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Defs

public section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

theorem access_after {c x u : ℂ} {g : ℂ → ℂ} (h : RayEnd c g u x) (hc : c ∈ mandelbrotSet)
    (n : ℕ) : squareIter n u ∈ allAccess g ((quadraticMap c)^[n] x) := by
  -- BEGIN PROOF
  refine ⟨power_direction_norm h.unit n, ?_⟩
  have hf := (continuous_quadraticMap c).iterate n
  have hl : Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝 x) := h.landing
  change Tendsto (dynRay g (squareIter n u)) (𝓝[>] (0 : ℝ)) (𝓝 ((quadraticMap c)^[n] x))
  refine ((hf.tendsto x).comp (hl.comp (scale_tendsto n))).congr' ?_
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  have hpow : 0 < (2 : ℝ)^n := by positivity
  change (quadraticMap c)^[n] (dynRay g u (t / 2^n)) = dynRay g (squareIter n u) t
  rw [ray_iterate h.chart.toExternalSeries h.unit (div_pos ht hpow) n, mul_div_cancel₀ _ hpow.ne']
  -- END PROOF

end LeanLibrary.DistinctLandingDensity
