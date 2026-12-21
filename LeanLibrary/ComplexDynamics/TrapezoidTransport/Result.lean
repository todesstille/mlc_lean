module

public import LeanLibrary.ComplexDynamics.TrapezoidTransport.Pull

/-! TrapezoidTransport — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidTransport

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

open LeanLibrary.TrapezoidGreen

variable {D : ℂ → ℂ} {Ω : Opens ℂ} {K : Set ℂ} {u : ℕ → ℂ → ℂ}

theorem across_limit (h : Valid d l a b) (ha : AnalyticOnNhd ℂ D (trapezoid d l a b))
    (hu : ∀ n, Continuous (u n)) (hf : ContinuousOn F (D '' trapezoid d l a b))
    (ht : TendstoUniformlyOn u F atTop (D '' trapezoid d l a b)) (hx : x ∈ Icc a b) :
    Tendsto (fun n => across (pull (u n) D) x (low d l x) (high d l x)) atTop
      (𝓝 (across (pull F D) x (low d l x) (high d l x))) := by
  refine edge_limit (compact ..) ha hu hf ht (γ := fun y => ⟨x,y⟩) ?_ ?_
  · simp only [Complex.mk_eq_add_mul_I];fun_prop
  · rw [uIcc_of_le (h.2 _ hx)]
    exact fun _ hy => mem.mpr ⟨hx,hy⟩

theorem along_limit (ha : AnalyticOnNhd ℂ D K) (hk : IsCompact K)
    (hu : ∀ n, Continuous (u n)) (hf : ContinuousOn F (D '' K))
    (ht : TendstoUniformlyOn u F atTop (D '' K)) (hab : a ≤ b)
    (hh : ∀ x ∈ Icc a b, bottom d l x ∈ K) :
    Tendsto (fun n => along (pull (u n) D) d l a b) atTop
      (𝓝 (along (pull F D) d l a b)) := by
  refine edge_limit hk ha hu hf ht (γ := bottom d l) ?_ ?_
  · unfold bottom low;simp only [Complex.mk_eq_add_mul_I];fun_prop
  · rw [uIcc_of_le hab];exact fun _ hx => hh _ hx

/-- Only continuity and the weak dbar derivative are needed. Neither
boundary injectivity nor nonvanishing of D' there is assumed. -/
theorem weak (h : Valid d l a b) (ha : AnalyticOnNhd ℂ D (trapezoid d l a b))
    (hi : InjOn D (interior (trapezoid d l a b))) (hs : D '' trapezoid d l a b ⊆ Ω)
    (hf : ContinuousOn F Ω) (hg : HasWeakConjWirtingerDerivOn volume Ω F G) :
    boundary (pull F D) d l a b =
      2*I*∫ z in D '' interior (trapezoid d l a b), G z := by
  have hk := compact d l a b
  obtain ⟨u,hu,ht,he⟩ := InteriorDbar.limits hg hf (hk.image_of_continuousOn ha.continuousOn) hs
  have hh (n) := (hu n).continuous
  have h₁ := along_limit ha hk hh (hf.mono hs) ht h.1 (fun _ hx => (sides h _ hx).1)
  have h₂ := along_limit ha hk hh (hf.mono hs) ht h.1 (fun _ hx => (sides h _ hx).2)
  have h₃ := across_limit h ha hh (hf.mono hs) ht (right_mem_Icc.mpr h.1)
  have h₄ := across_limit h ha hh (hf.mono hs) ht (left_mem_Icc.mpr h.1)
  exact tendsto_nhds_unique_of_eventuallyEq ((h₁.sub h₂).add (h₃.sub h₄))
    ((he _ (image_mono interior_subset)).const_mul (2*I))
    (Eventually.of_forall (fun n => smooth_image h ha hi (hu n)))

end LeanLibrary.TrapezoidTransport
