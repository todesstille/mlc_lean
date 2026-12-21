module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Defs

public section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

theorem positive_drift {f W L : ℂ → ℂ} {a : ℂ}
    (ht : Tendsto L (𝓝 a) (𝓝 1))
    (he : ∀ᶠ z in 𝓝[≠] a, f z ≠ a ∧ W (f z) - W z = L z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball a r, z ≠ a →
      f z ≠ a ∧ (W z).re + 1/2 ≤ (W (f z)).re := by
  -- BEGIN PROOF
  have hl : Tendsto (fun z => (L z).re) (𝓝[≠] a) (𝓝 1) := by
    have hc := (Complex.continuous_re.tendsto 1).comp ht
    rw [Complex.one_re] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (he.and (hl.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  refine ⟨r, hr, fun z hz hn => ?_⟩
  have hh := hsub ⟨hz, mem_compl_singleton_iff.mpr hn⟩
  refine ⟨hh.1.1, ?_⟩
  have hre := congrArg Complex.re hh.1.2
  rw [Complex.sub_re] at hre
  have hlarge : (1 / 2 : ℝ) < (L z).re := hh.2
  linarith
  -- END PROOF

end LeanLibrary.ParabolicDrift
