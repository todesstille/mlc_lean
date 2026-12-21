module

public import LeanLibrary.ComplexDynamics.RadialBranch.Defs

public section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem enter_via_inverse {p : ℕ} {c x : ℂ} {B f P : ℂ → ℂ} (hp : 0 < p) (h : Branch p c x 1 B)
    (hf : Tendsto f (𝓝 0) (𝓝 1)) (hi : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f (t:ℂ) ∈ disk)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), B (f t) = P t) : EntersLocus p P := by
  -- BEGIN PROOF
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb := (hf.comp ht).eventually (branch_inside hp h)
  change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P (t : ℂ) ∈ locus p
  filter_upwards [hb, hi, ht.eventually he] with t ht' hdt heq
  exact heq ▸ (ht' hdt).1
  -- END PROOF

end LeanLibrary.RadialBranch
