module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Poincare
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! ConformalEnergy — Identification. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConformalEnergy

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open LeanLibrary.ConformalPullback LeanLibrary.Beltrami
variable {f : ℂ → ℂ} {Δ Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

open LeanLibrary.DiskTrace

/-- Null sets can be pulled back without a global Lipschitz bound. -/
theorem pull_ae (h : ConformalOn f Ω Δ) {P : ℂ → Prop}
    (hp : ∀ᵐ w ∂volume.restrict (Δ : Set ℂ), P w) :
    ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), P (f z) := by
  rw [ae_iff,Measure.restrict_apply' h.target.measurableSet] at hp
  rw [ae_iff,Measure.restrict_apply' h.source.measurableSet]
  have hg := (conformal_inverse h).differentiableOn.restrictScalars ℝ
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.mono inter_subset_right) hp)
  intro z hz
  exact ⟨f z,⟨hz.1,h.bijective.mapsTo hz.2⟩,h.bijective.injOn.leftInvOn_invFunOn hz.2⟩

theorem subsequence {φ : ℕ → TestFunction Ω ℝ ⊤} {u : W1p volume Ω p}
    (ht : Tendsto (fun n => W1p.ofTestFunctionₗ volume Ω p (φ n)) atTop (𝓝 u)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      Tendsto (fun n => φ (k n) z) atTop (𝓝 (W1p.value u z)) := by
  have ha : Tendsto (fun n => testFunctionLp (mu := volume) p (φ n)) atTop (𝓝 (W1p.value u)) := by
    simpa only [comp_def,W1p.valueL_apply,W1p.value_ofTestFunctionₗ] using
      (W1p.valueL.continuous.tendsto _).comp ht
  obtain ⟨k,hk,hv⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hv,ae_all_iff.mpr (fun n => testFunctionLp_apply_ae (mu := volume) p (φ n))]
    with z hz he
  exact hz.congr (fun n => he (k n))

theorem identify (h : ConformalOn f Ω Δ) {φ : ℕ → TestFunction Δ ℝ ⊤}
    {u : W1p volume Δ p} {v : W1p volume Ω p}
    (hu : Tendsto (fun n => W1p.ofTestFunctionₗ volume Δ p (φ n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => W1p.ofTestFunctionₗ volume Ω p (pull h (φ n))) atTop (𝓝 v)) :
    W1p.value v =ᵐ[volume.restrict (Ω : Set ℂ)] W1p.value u ∘ f := by
  obtain ⟨k,hk,h₁⟩ := subsequence hu
  obtain ⟨l,hl,h₂⟩ := subsequence (φ := fun n => pull h (φ (k n))) (hv.comp hk.tendsto_atTop)
  filter_upwards [h₂,pull_ae h h₁,ae_restrict_mem h.source.measurableSet] with z hz hw he
  exact tendsto_nhds_unique_of_eventuallyEq hz (hw.comp hl.tendsto_atTop)
    (Eventually.of_forall (fun n => pull_apply h _ he))

end LeanLibrary.ConformalEnergy
