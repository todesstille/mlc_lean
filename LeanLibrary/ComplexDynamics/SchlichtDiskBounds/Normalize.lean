module

public import LeanLibrary.ComplexDynamics.FixedCopyStart.Result

/-! Two-point and logarithmic derivative bounds in physical parameter disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtDiskBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {a x y z : ℂ} {r t s : ℝ}

structure Disk (f : ℂ → ℂ) (a : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ f (ball a r)
  injective : InjOn f (ball a r)

theorem Disk.regular (h : Disk f a r) (hz : z ∈ ball a r) :
    deriv f z ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.analytic z hz)).mp
    ⟨_,isOpen_ball.mem_nhds hz,h.injective⟩

theorem Disk.center (h : Disk f a r) : 0 < ‖deriv f a‖ :=
  norm_pos_iff.mpr (h.regular (mem_ball_self h.pos))

theorem Disk.zoom (h : Disk f a r) (hz : z ∈ ball 0 1) :
    HasDerivAt (rescale f a r) (deriv f (a + r*z)/deriv f a) z := by
  have hn := h.regular (mem_ball_self h.pos)
  have he : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.pos.ne'
  have hu : HasDerivAt (fun t : ℂ => a+r*t) (r:ℂ) z := by
    simpa using ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add a
  rw [show deriv f (a+r*z)/deriv f a = deriv f (a+r*z)*r / (r * deriv f a) by field_simp]
  exact ((((h.analytic _ ((rescale_maps h.pos).1 hz)).differentiableAt.hasDerivAt).comp
    z hu).sub_const (f a)).div_const _

theorem Disk.schlicht (h : Disk f a r) : IsSchlicht (rescale f a r) := by
  have hd := h.regular (mem_ball_self h.pos)
  have hn := mul_ne_zero (ofReal_ne_zero.mpr h.pos.ne') hd
  obtain ⟨hm,hi⟩ := rescale_maps (w := a) h.pos
  refine isSchlicht_iff.mpr ⟨fun z hz => (h.zoom hz).differentiableAt.differentiableWithinAt,
    ?_,by simp [rescale],?_⟩
  · intro x hx y hy he
    exact hi (h.injective (hm hx) (hm hy) (sub_left_inj.mp ((div_left_inj₀ hn).mp he)))
  · rw [(h.zoom (mem_ball_self zero_lt_one)).deriv]
    simp [hd]

theorem Disk.relative (h : Disk f a r) (hz : dist z a ≤ r/2) :
    let t := dist z a / r
    let s := ‖deriv f z‖ / ‖deriv f a‖
    0 ≤ t ∧ t ≤ 1/2 ∧ (1-t)/(1+t)^3 ≤ s ∧ s ≤ (1+t)/(1-t)^3 := by
  have hr := h.pos
  let v := (z-a)/(r:ℂ)
  have hv : ‖v‖ = dist z a / r := by
    rw [dist_eq_norm];simp [v,abs_of_pos hr]
  have hb : dist z a/r ≤ 1/2 := by rw [div_le_iff₀ hr];linarith
  have hm : v ∈ ball 0 1 := mem_ball_zero_iff.mpr (by rw [hv]; linarith)
  have he : a+r*v = z := by
    rw [show v = (z-a)/(r:ℂ) from rfl, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')]
    abel
  have hh := norm_deriv_bounds_of_isSchlicht h.schlicht hm
  rw [(h.zoom hm).deriv,he,hv,norm_div] at hh
  exact ⟨by positivity,hb,hh⟩

end LeanLibrary.SchlichtDiskBounds
