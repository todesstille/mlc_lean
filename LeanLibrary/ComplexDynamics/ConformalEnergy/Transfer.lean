module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Identification
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! ConformalEnergy — Transfer. -/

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

theorem converges (h : ConformalOn f Ω Δ) (hb : IsBounded (Ω : Set ℂ))
    {φ : ℕ → TestFunction Δ ℝ ⊤} {u : W1p volume Δ 2}
    (hu : Tendsto (fun n => W1p.ofTestFunctionₗ volume Δ 2 (φ n)) atTop (𝓝 u)) :
    ∃ v : W1p volume Ω 2,
      Tendsto (fun n => W1p.ofTestFunctionₗ volume Ω 2 (pull h (φ n))) atTop (𝓝 v) := by
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  have hc := (W1p.gradientL.continuous.tendsto _).comp hu
  have ht := (cauchySeq_iff_tendsto_dist_atTop_0.mp hc.cauchySeq).const_mul (2*r+1)
  rw [mul_zero] at ht
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  simpa only [dist_eq_norm,comp_apply,W1p.gradientL_apply,map_sub,W1p.gradient_sub]
    using on_tests h hr (φ n.1) (φ n.2)

/-- Pullback in the zero-trace space. Boundedness is only needed on
the receiving side. No continuity of the conformal map at the boundary
and no boundary regularity of either domain are required. -/
theorem transfer (h : ConformalOn f Ω Δ) (hb : IsBounded (Ω : Set ℂ))
    {u : W1p volume Δ 2} (hu : u ∈ w1p0Submodule volume Δ 2) :
    ∃ v : W1p volume Ω 2, v ∈ w1p0Submodule volume Ω 2 ∧
      W1p.value v =ᵐ[volume.restrict (Ω : Set ℂ)] W1p.value u ∘ f ∧
      ‖W1p.gradient v‖ = ‖W1p.gradient u‖ := by
  obtain ⟨φ,ht,_,hg⟩ := approximate hu
  obtain ⟨v,hv⟩ := converges h hb ht
  refine ⟨v,?_,identify h ht hv,?_⟩
  · rw [← SetLike.mem_coe,coe_w1p0Submodule,mem_closure_iff_seq_limit]
    exact ⟨_,fun n => ⟨pull h (φ n),rfl⟩,hv⟩
  have ht' := ((W1p.gradientL.continuous.tendsto _).comp hv).norm
  simp only [Function.comp_apply,W1p.gradientL_apply] at ht'
  exact tendsto_nhds_unique_of_eventuallyEq ht' hg.norm
    (Eventually.of_forall (fun n => invariance h (φ n)))

theorem transfer_given (h : ConformalOn f Ω Δ) (hb : IsBounded (Ω : Set ℂ))
    {u : W1p volume Δ 2} {v : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Δ 2)
    (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set ℂ)] W1p.value u ∘ f) :
    v ∈ w1p0Submodule volume Ω 2 ∧ ‖W1p.gradient v‖ = ‖W1p.gradient u‖ := by
  obtain ⟨w,hw,ha,he⟩ := transfer h hb hu
  rw [show v = w from W1p.ext_value (Lp.ext (hv.trans ha.symm))]
  exact ⟨hw,he⟩

end LeanLibrary.ConformalEnergy
