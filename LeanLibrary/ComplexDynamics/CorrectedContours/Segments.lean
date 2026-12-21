module

public import LeanLibrary.ComplexDynamics.CorrectedIntegrals.Result

/-! Apply the trace estimate to the inclined and cross edges of the sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CorrectedContours

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
variable {a b d l x y R : ℝ} {D F : ℂ → ℂ} {g : ℝ → ℝ} {v u : ℂ} {γ : ℝ → ℂ}

def segment (F D : ℂ → ℂ) (v : ℂ) (γ : ℝ → ℂ) (u : ℂ) (a b : ℝ) :=
  corrected (F ∘ D ∘ γ) (D ∘ γ) (fun x => deriv D (γ x)*u) v a b

def side (F D : ℂ → ℂ) (v : ℂ) (d l a b : ℝ) :=
  segment F D v (bottom d l) (1+d • I) a b

def column (x y : ℝ) : ℂ := ⟨x,y⟩

def cross (F D : ℂ → ℂ) (v : ℂ) (x a b : ℝ) :=
  segment F D v (column x) I a b

theorem side_speed (d l t : ℝ) : HasDerivAt (bottom d l) (1+d • I) t := by
  have he := (hasDerivAt_id' t).ofReal_comp.add ((low_diff d l t).ofReal_comp.mul_const I)
  unfold bottom
  simp only [Complex.mk_eq_add_mul_I,Complex.real_smul]
  rw [Complex.ofReal_one] at he
  exact he

theorem cross_speed (x t : ℝ) : HasDerivAt (column x) I t := by
  have he := ((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (x:ℂ)
  unfold column
  simp only [Complex.mk_eq_add_mul_I]
  rw [Complex.ofReal_one,one_mul] at he
  exact he

theorem traces (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hγ : ∀ t, HasDerivAt γ u t) (hs : MapsTo γ (Icc a b) slit) :
    ContinuousOn (F ∘ D ∘ γ) (Icc a b) ∧
      ContinuousOn (fun t => deriv D (γ t)*u) (Icc a b) := by
  have hc : ContinuousOn γ (Icc a b) := (continuous_iff_continuousAt.mpr
    (fun t => (hγ t).continuousAt)).continuousOn
  exact ⟨hf.comp_continuousOn (ha.continuousOn.comp hc hs),
    (ha.deriv.continuousOn.comp hc hs).mul continuousOn_const⟩

theorem split_at (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hγ : ∀ t, HasDerivAt γ u t) (hs : MapsTo γ (Icc a b) slit)
    (v : ℂ) (hx : x ∈ Icc a b) :
    segment F D v γ u a x + segment F D v γ u x b = segment F D v γ u a b := by
  obtain ⟨h₁,h₂⟩ := traces ha hf hγ hs
  exact CorrectedIntegrals.join h₁ h₂ v _ hx

theorem estimate (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hγ : ∀ t, HasDerivAt γ u t) (hs : MapsTo γ (Icc a b) slit) (hab : a ≤ b)
    (hr : ∀ t ∈ Icc a b, dist (D (γ t)) v ≤ R)
    (hc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist ((F ∘ D) (γ x)) ((F ∘ D) (γ y)) ≤ g y - g x) :
    ‖segment F D v γ u a b‖ ≤ (g b-g a)*R := by
  obtain ⟨h₁,h₂⟩ := traces ha hf hγ hs
  exact CorrectedIntegrals.estimate ⟨hab,h₁,h₂,fun t ht =>
    (ha (γ t) (hs ht)).differentiableAt.hasDerivAt.comp t (hγ t),hr,hc⟩

end LeanLibrary.CorrectedContours
