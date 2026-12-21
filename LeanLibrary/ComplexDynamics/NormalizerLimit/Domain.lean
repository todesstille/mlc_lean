module

public import LeanLibrary.ComplexDynamics.PetalLimit.Result

public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! Connectedness of the cubic model domain on the sphere. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizerLimit

open LeanLibrary.InouShishikura LeanLibrary.SchlichtReciprocal
open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {φ : ℂ → ℂ} {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem origin : (0:ℂ) ∈ domainV := Or.inl rfl

def ray (z : ℂ) (t : ℝ) := (z+0.18)/t-0.18

theorem outside (hz : z ∉ ellipse) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ray z t ∉ ellipse := by
  intro he
  apply hz
  change ((z.re+0.18)/1.24)^2+(z.im/1.04)^2 ≤ 1
  unfold ellipse ray at he
  simp only [mem_ofPred_eq,sub_re,sub_im,div_ofReal_re,div_ofReal_im,add_re,add_im] at he
  norm_num at he
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg t)
  have heq : ((z.re+0.18)/1.24)^2+(z.im/1.04)^2 =
      (((z.re+0.18)/t/1.24)^2+(z.im/t/1.04)^2)*t^2 := by field_simp
  rw [heq]
  norm_num
  exact hh.trans (show 1*t^2 ≤ 1 by nlinarith)

def arc (z : ℂ) (t : ℝ) := -4*(t:ℂ)*(z+0.18-0.18*t)/((t:ℂ)+(z+0.18-0.18*t))^2

theorem denom (hz : z ∉ ellipse) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (t:ℂ)+(z+0.18-0.18*t) ≠ 0 := by
  intro he
  rcases ht.1.eq_or_lt with h|h
  · subst t
    norm_num at he
    apply hz
    rw [eq_neg_of_add_eq_zero_left he]
    norm_num [ellipse]
  apply outside hz h ht.2
  have hx : ray z t = -1 := by
    unfold ray
    apply sub_eq_iff_eq_add.mpr
    rw [div_eq_iff (by exact_mod_cast h.ne' : (t:ℂ) ≠ 0)]
    linear_combination he
  rw [hx];exact exterior_open.2.2

theorem arc_in (hz : z ∉ ellipse) :
    ∃ V ⊆ domainV, (0:ℂ) ∈ V ∧ L z ∈ V ∧ IsPreconnected V := by
  have ha : ContinuousOn (arc z) (Icc 0 1) := by
    unfold arc
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero 2 (denom hz t ht))
  refine ⟨_,?_,?_,?_,isPreconnected_Icc.image _ ha⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · subst t;simpa [arc] using origin
    refine Or.inr ⟨ray z t,outside hz h ht.2,?_⟩
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    unfold ray L arc
    have he : 1+((z+0.18)/(t:ℂ)-0.18) =
        ((t:ℂ)+(z+0.18-0.18*t))/t := by field_simp
    rw [he,div_pow,div_div_eq_mul_div]
    congr 1
    field_simp
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [arc]⟩
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,by norm_num [arc,L]⟩

theorem connected : IsPreconnected domainV := by
  have H (z : ℂ) (hz : z ∈ domainV) :
      ∃ V ⊆ domainV, (0:ℂ) ∈ V ∧ z ∈ V ∧ IsPreconnected V := by
    rcases hz with h|⟨w,hw,rfl⟩
    · subst z
      exact ⟨{0},singleton_subset_iff.mpr origin,rfl,rfl,isPreconnected_singleton⟩
    exact arc_in hw
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨A,hA,h₁,hx',ha⟩ := H x hx
  obtain ⟨B,hB,h₂,hy',hb⟩ := H y hy
  exact ⟨A ∪ B,union_subset hA hB,Or.inl hx',Or.inr hy',ha.union 0 h₁ h₂ hb⟩

end LeanLibrary.NormalizerLimit
