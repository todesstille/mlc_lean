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

theorem nearby_pair {P : ℝ → Prop} {q : ℚ} (h : ∀ᶠ t in 𝓝 (q : ℝ), P t) :
    ∃ n : ℕ, ∃ r : ℚ, P (q : ℝ) ∧ P (r : ℝ) ∧
      (2:ℝ)^n * r = 2^n * q + 1/2 := by
  -- BEGIN PROOF
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (q : ℝ) + (1 / 2 : ℝ)^n / 2) atTop (𝓝 (q : ℝ)) := by
    simpa only [zero_div, add_zero] using tendsto_const_nhds.add (hpow.div_const 2)
  obtain ⟨n, hn⟩ := (ht.eventually h).exists
  refine ⟨n, q + (1 / 2 : ℚ)^n / 2, mem_of_mem_nhds h, ?_, ?_⟩
  · push_cast
    exact hn
  · push_cast
    rw [div_pow, one_pow]
    field_simp
    <;> ring
  -- END PROOF

end LeanLibrary.DistinctLandingDensity
