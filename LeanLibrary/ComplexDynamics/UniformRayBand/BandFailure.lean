module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Defs

public section

namespace LeanLibrary.UniformRayBand

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar

theorem band_failure {g : ℂ → ℂ} {U : Set ℂ} {D ε : ℝ}
    (hn : ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), goodBand g U D ε t) :
    ∃ (t : ℕ → ℝ) (u : ℕ → ℂ) (v : ℕ → ℝ), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, v n ∈ Icc (1 : ℝ) D) ∧
      ∀ n, ¬ (dynRay g (u n) (t n) ∈ U ∧
        dist (dynRay g (u n) (t n)) (dynRay g (u n) (v n * t n)) < ε) := by
  -- BEGIN PROOF
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), ¬ goodBand g U D ε t := by
    simpa only [Filter.Frequently, not_not] using hn
  have hc : (0 : ℝ) ∈ closure {t : ℝ | ¬ goodBand g U D ε t ∧ 0 < t} :=
    mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp hf)
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  have hb (n : ℕ) : ∃ u : ℂ, ∃ v : ℝ, ‖u‖ = 1 ∧ v ∈ Icc 1 D ∧
      ¬ (dynRay g u (t n) ∈ U ∧ dist (dynRay g u (t n)) (dynRay g u (v * t n)) < ε) := by
    have hbad : ¬ goodBand g U D ε (t n) := (ht n).1
    unfold goodBand at hbad
    obtain ⟨u, hu⟩ := not_forall.mp hbad
    obtain ⟨hu₁, hu₂⟩ := not_forall.mp hu
    obtain ⟨v, hv⟩ := not_forall.mp hu₂
    obtain ⟨hv₁, hv₂⟩ := not_forall.mp hv
    exact ⟨u, v, hu₁, hv₁, hv₂⟩
  choose u v hu hv he using hb
  exact ⟨t, u, v, fun n => (ht n).2, hlim, hu, hv, he⟩
  -- END PROOF

end LeanLibrary.UniformRayBand
