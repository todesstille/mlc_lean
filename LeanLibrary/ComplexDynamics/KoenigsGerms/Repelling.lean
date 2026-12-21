module

public import LeanLibrary.ComplexDynamics.KoenigsGerms.Attracting

/-! KoenigsGerms — Repelling. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.KoenigsGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

theorem repelling (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u x ∧ u x = 0 ∧ deriv u x = 1 ∧
      ∀ᶠ z in 𝓝 x, u (f z) = deriv f x * u z := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans ha)
  obtain ⟨g,hg⟩ := coordinate_of_regular hf hn
  have hg' := hg.inverse
  have hgr := hg.right
  have hgl := hg.left
  have hgx := hgl.self_of_nhds
  rw [hx] at hg' hgr hgx
  have hd : deriv g x = (deriv f x)⁻¹ := (HasDerivAt.of_local_left_inverse hg'.continuousAt
    (by rw [hgx];exact hf.differentiableAt.hasDerivAt) hn hgr).deriv
  obtain ⟨u,hu,hu',hu'',he⟩ := attracting hg' hgx
    (by rw [hd,norm_inv]; exact inv_lt_one_of_one_lt₀ ha) (by rw [hd];exact inv_ne_zero hn)
  refine ⟨u,hu,hu',hu'',?_⟩
  have hl := hf.continuousAt.tendsto
  rw [hx] at hl
  filter_upwards [hgl,hl.eventually he] with z h₁ h₂
  rw [h₁,hd] at h₂
  rw [h₂,mul_inv_cancel_left₀ hn]

/-- Linear coordinate and its local inverse. Only germs are fixed,
so later domains can be shrunk simultaneously on the two sides. -/
structure Linear (f : ℂ → ℂ) (x a : ℂ) (u v : ℂ → ℂ) : Prop where
  expands : 1 < ‖a‖
  origin : u x = 0
  tangent : deriv u x = 1
  regular : Coordinate u x v
  law : ∀ᶠ z in 𝓝 x, u (f z) = a * u z
  law' : ∀ᶠ z in 𝓝 (0 : ℂ), f (v z) = v (a*z)

theorem linearize (hf : AnalyticAt ℂ f x) (hx : f x = x) (hd : deriv f x = a)
    (ha : 1 < ‖a‖) : ∃ u v, Linear f x a u v := by
  subst a
  obtain ⟨u,hu,hu',ht,he⟩ := repelling hf hx ha
  obtain ⟨v,hv⟩ := coordinate_of_regular hu (ht.symm ▸ one_ne_zero)
  have he' := hv.right
  have hv' := hv.inverse
  have hx' := hv.left.self_of_nhds
  rw [hu'] at he' hv' hx'
  refine ⟨u,v,ha,hu',ht,hv,he,?_⟩
  have hvx := hv'.continuousAt.tendsto
  have hfx := hf.continuousAt.tendsto
  rw [hx'] at hvx
  rw [hx] at hfx
  filter_upwards [hvx.eventually he,he',(hfx.comp hvx).eventually hv.left] with z hz hz' h
  simp only [comp_apply,hz,hz'] at h
  exact h.symm

end LeanLibrary.KoenigsGerms
