module

public import TauCeti.Analysis.Complex.Conformal.Montel.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! Division by a single half-plane Blaschke factor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSampling

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {f g : ℂ → ℂ} {z w c : ℂ} {x r R B : ℝ} {n N : ℕ}

def right := {z : ℂ | 0 < z.re}

def node (x : ℝ) (z : ℂ) := (z-x)/(z+x)

def cayley (x : ℝ) (t : ℂ) := x * (1+t)/(1-t)

theorem right_open : IsOpen right := isOpen_lt continuous_const continuous_re

theorem node_denom (hx : 0 < x) (hz : z ∈ right) : z + x ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [add_re,ofReal_re,zero_re] at he
  change 0 < z.re at hz
  linarith

theorem node_inside (hx : 0 < x) (hz : z ∈ right) : node x z ∈ ball 0 1 := by
  change 0 < z.re at hz
  rw [mem_ball_zero_iff,node,norm_div,div_lt_one (norm_pos_iff.mpr (node_denom hx hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_sub,normSq_add,conj_ofReal, mul_re,ofReal_re,ofReal_im]
  nlinarith

theorem cayley_node (hx : 0 < x) (hz : z ∈ right) : cayley x (node x z) = z := by
  have hn := node_denom hx hz
  have hc : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hu : 1 - node x z ≠ 0 := by
    have hh := mem_ball_zero_iff.mp (node_inside hx hz)
    exact sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one];linarith))
  rw [cayley,div_eq_iff hu,node]
  field_simp
  ring

theorem cayley_denom (hz : z ∈ ball (0:ℂ) 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one];exact (mem_ball_zero_iff.mp hz).ne'))

theorem cayley_maps (hx : 0 < x) : MapsTo (cayley x) (ball 0 1) right := by
  intro z hz
  have hn := normSq_pos.mpr (cayley_denom hz)
  have he := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr (mem_ball_zero_iff.mp hz)
  rw [← normSq_eq_norm_sq,normSq_apply] at he
  change 0 < (cayley x z).re
  rw [cayley,div_re,← add_div]
  refine div_pos ?_ hn
  simp only [mul_re,mul_im,sub_re,sub_im,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im]
  linarith [mul_lt_mul_of_pos_left he hx]

def remove (f : ℂ → ℂ) (x : ℝ) (z : ℂ) := dslope f (x:ℂ) z * (z+x)

theorem remove_analytic (hx : 0 < x) (hf : AnalyticOnNhd ℂ f right) :
    AnalyticOnNhd ℂ (remove f x) right := by
  have hm : (x:ℂ) ∈ right := hx
  have hd := (Complex.differentiableOn_dslope (right_open.mem_nhds hm)).mpr hf.differentiableOn
  exact (hd.mul (differentiableOn_id.add_const _)).analyticOnNhd right_open

theorem remove_identity (hx : 0 < x) (hz : z ∈ right) (he : f x = 0) :
    remove f x z * node x z = f z := by
  have hd := node_denom hx hz
  have h := sub_smul_dslope f (x:ℂ) z
  rw [smul_eq_mul,he,sub_zero] at h
  rw [remove,node,← h]
  field_simp

theorem schwarz_node (hx : 0 < x) (hz : z ∈ right) (hf : AnalyticOnNhd ℂ f right)
    (hb : ∀ t ∈ right, ‖f t‖ ≤ B) (he : f x = 0) :
    ‖f z‖ ≤ B * ‖node x z‖ := by
  have hc : AnalyticOnNhd ℂ (cayley x) (ball 0 1) :=
    fun _ hu => (analyticAt_const.fun_mul (analyticAt_const.fun_add analyticAt_id)).fun_div
      (analyticAt_const.fun_sub analyticAt_id) (cayley_denom hu)
  have hg := hf.comp hc (cayley_maps hx)
  have h0 : (f ∘ cayley x) 0 = 0 := by simpa [cayley]
  have hm : MapsTo (f ∘ cayley x) (ball 0 1) (closedBall ((f ∘ cayley x) 0) B) := by
    rw [h0]
    exact fun _ ht => mem_closedBall_zero_iff.mpr (hb _ (cayley_maps hx ht))
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hm (node_inside hx hz)
  rwa [h0,comp_apply,cayley_node hx hz,dist_zero_right,dist_zero_right,div_one] at hs

theorem remove_bound (hx : 0 < x) (hf : AnalyticOnNhd ℂ f right)
    (hb : ∀ t ∈ right, ‖f t‖ ≤ B) (he : f x = 0) :
    ∀ z ∈ right, ‖remove f x z‖ ≤ B := by
  intro z hz
  have h {u} (hu : u ∈ right) (hn : u ≠ (x:ℂ)) : ‖remove f x u‖ ≤ B := by
    have hh := schwarz_node hx hu hf hb he
    rw [← remove_identity hx hu he,norm_mul] at hh
    exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr
      (div_ne_zero (sub_ne_zero.mpr hn) (node_denom hx hu)))
  by_cases hn : z = (x:ℂ)
  · subst z
    apply le_of_tendsto ((remove_analytic hx hf _ hz).continuousAt.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({(x:ℂ)}ᶜ : Set ℂ))))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (right_open.mem_nhds hz)]
      with u hn hu using h hu hn
  · exact h hz hn

end LeanLibrary.AbelSampling
