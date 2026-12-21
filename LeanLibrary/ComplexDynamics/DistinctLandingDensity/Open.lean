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

theorem rational_nearby {P : ℝ → Prop} {a : ℝ} (h : ∀ᶠ t in 𝓝 a, P t) :
    ∃ q : ℚ, ∀ᶠ t in 𝓝 (q : ℝ), P t := by
  -- BEGIN PROOF
  have hm : {t : ℝ | P t} ∈ 𝓝 a := h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show a - ε < a + ε by linarith)
  have hq : (q : ℝ) ∈ ball a ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨q, mem_of_superset (isOpen_ball.mem_nhds hq) hb⟩
  -- END PROOF

end LeanLibrary.DistinctLandingDensity
