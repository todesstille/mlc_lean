module

public import LeanLibrary.ComplexDynamics.SheetVariation.Weight

/-! SheetVariation — Arc. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVariation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

open LeanLibrary.WindowOscillation

open LeanLibrary.LiftSmoothing
variable {D : ℂ → ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

variable {T : ℝ} {K : Set ℂ}

theorem arc (hd : AnalyticOnNhd ℂ D K) (hf : ContDiff ℝ 1 F)
    (hT : 0 < T) (ht : ∀ z ∈ K, T ≤ ‖deriv D z‖)
    {γ : ℝ → ℂ} {i : ℂ} (hu : ∀ t, HasDerivAt γ i t) (hi : ‖i‖ = 1)
    (hs : MapsTo γ (Icc a b) K) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (F (D (γ x))) (F (D (γ y))) ≤ ∫ t in Icc a b, weight D F T (γ t) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have ha := hd.continuousOn.comp hc.continuousOn hs
  have hb := hd.deriv.continuousOn.comp hc.continuousOn hs
  refine WindowOscillation.line (f:=F ∘ D ∘ γ) (h:=weight D F T ∘ γ)
    (f':=fun t => fderiv ℝ F (D (γ t)) (deriv D (γ t)*i))
    ((continuous hd hf T).comp hc.continuousOn hs) (fun _ => cost_nonneg _ _ hT _) ?_
    (((hf.continuous_fderiv one_ne_zero).comp_continuousOn ha).clm_apply
      (hb.mul continuousOn_const)) ?_ hx hy
  · intro t h
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      ((hd _ (hs h)).differentiableAt.hasDerivAt.comp t (hu t))
  intro t h
  refine (apply_bound _ _ _).trans ?_
  rw [norm_mul,hi,mul_one,comp_apply,weight,le_div_iff₀ hT,sq,mul_assoc,mul_assoc]
  have hv := nonneg (fderiv ℝ F) (D (γ t))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (ht _ (hs h)) hv

theorem control (hd : AnalyticOnNhd ℂ D (window a b c d)) (hf : ContDiff ℝ 1 F)
    (hT : 0 < T) (ht : ∀ z ∈ window a b c d, T ≤ ‖deriv D z‖) :
    Controlled (F ∘ D) (weight D F T) a b c d := by
  refine ⟨continuous hd hf T,cost_nonneg D F hT,?_,?_⟩
  · intro x hx y hy y' hy'
    exact arc hd hf hT ht (γ:=fun t => ⟨x,t⟩) (CorrectedContours.cross_speed x)
      norm_I (fun _ h => mem.mpr ⟨hx,h⟩) hy hy'
  · intro y hy x hx x' hx'
    have hh (t) : HasDerivAt (fun s : ℝ => (⟨s,y⟩:ℂ)) 1 t := by
      simpa only [Complex.mk_eq_add_mul_I,ofReal_one] using
        (hasDerivAt_id' t).ofReal_comp.add_const ((y:ℂ)*I)
    exact arc hd hf hT ht hh norm_one (fun _ h => mem.mpr ⟨h,hy⟩) hx hx'

end LeanLibrary.SheetVariation
