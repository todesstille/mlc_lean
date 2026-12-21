module

public import LeanLibrary.ComplexDynamics.BackwardHeight.Defs

public section

namespace LeanLibrary.BackwardHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier

theorem height_gain {D : ℝ} {a : ℝ → ℂ} {F : ℂ → ℂ → ℂ} {q : ℕ} {A : ℂ} {r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hd : DriftBox q A F r) (he : follows (F 0) a D)
    (hn : ∀ t : ℝ, 0 < t → a t ≠ 0)
    (hl : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 < t → t ≤ s →
      (petalRecip q A (a (D*t))).re + 1/2 ≤ (petalRecip q A (a t)).re := by
  -- BEGIN PROOF
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖a t‖ < r :=
    hl.norm.eventually_lt_const (by simpa only [norm_zero] using hr)
  obtain ⟨s, hs, hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  refine ⟨s, hs, fun t ht hts => ?_⟩
  have hnorm : ‖a t‖ < r := hs' (show t ∈ Ioc 0 s from ⟨ht, hts⟩)
  have hg := hd 0 le_rfl hr (a t) hnorm (hn t ht)
  rw [Complex.ofReal_zero, he t ht] at hg
  exact zero_shift hq hg
  -- END PROOF

end LeanLibrary.BackwardHeight
