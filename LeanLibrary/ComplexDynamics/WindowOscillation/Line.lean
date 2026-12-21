module

public import LeanLibrary.ComplexDynamics.WindowSlices.Result

/-! A boundary estimate for open maps by uniformly approximating smooth maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowOscillation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

theorem ordered_line {f f' : ℝ → ℂ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hn : ∀ t, 0 ≤ h t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf : ContinuousOn f' (Icc a b)) (hh : ∀ t ∈ Icc a b, ‖f' t‖ ≤ h t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : x ≤ y) :
    dist (f x) (f y) ≤ ∫ t in Icc a b, h t := by
  have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hh' : ∀ t ∈ uIcc x y, HasDerivAt f (f' t) t := by
    rw [uIcc_of_le he]
    exact fun t ht => hd _ (hs ht)
  rw [dist_comm,dist_eq_norm,← intervalIntegral.integral_eq_sub_of_hasDerivAt hh'
    ((hf.mono hs).intervalIntegrable_of_Icc he)]
  refine (intervalIntegral.norm_integral_le_integral_norm he).trans ?_
  rw [intervalIntegral.integral_of_le he,← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn h (Icc a b) := hc.integrableOn_compact isCompact_Icc
  exact (setIntegral_mono_on ((hf.mono hs).norm.integrableOn_compact isCompact_Icc)
    (hi.mono_set hs) measurableSet_Icc (fun t ht => hh t (hs ht))).trans
      (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall (fun _ ht => hs ht)))

theorem line {f f' : ℝ → ℂ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hn : ∀ t, 0 ≤ h t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf : ContinuousOn f' (Icc a b)) (hh : ∀ t ∈ Icc a b, ‖f' t‖ ≤ h t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (f x) (f y) ≤ ∫ t in Icc a b, h t := by
  rcases le_total x y with hxy|hyx
  · exact ordered_line hc hn hd hf hh hx hy hxy
  rw [dist_comm]
  exact ordered_line hc hn hd hf hh hy hx hyx

structure Controlled (F : ℂ → ℂ) (g : ℂ → ℝ) (a b c d : ℝ) : Prop where
  continuous : ContinuousOn g (window a b c d)
  nonneg : ∀ z, 0 ≤ g z
  vert : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ y' ∈ Icc c d,
    dist (F ⟨x,y⟩) (F ⟨x,y'⟩) ≤ ∫ t in Icc c d, g ⟨x,t⟩
  horiz : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b,
    dist (F ⟨x,y⟩) (F ⟨x',y⟩) ≤ ∫ t in Icc a b, g ⟨t,y⟩

end LeanLibrary.WindowOscillation
