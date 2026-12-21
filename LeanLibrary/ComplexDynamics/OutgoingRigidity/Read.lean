module

public import LeanLibrary.ComplexDynamics.UpperHornAnchor.Result

/-! Reading an Abel displacement by a ratio on arbitrarily deep disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingRigidity

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}

def scaled (f : ℂ → ℂ) (z v : ℂ) := (f (z+v)-f z) / deriv f z

theorem scaled_eq (d : Disk f z R) (hv : v ≠ 0) :
    scaled f z v = v / ratio (rescale f z R) (v/R) := by
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast d.positive.ne'
  rw [ratio_formula d.schlicht (div_ne_zero hv hr),rescale,mul_div_cancel₀ _ hr,
    div_div_eq_mul_div,scaled]
  have hd := d.regular
  field_simp

theorem flat {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hd : ∀ᶠ n in atTop, Disk (F n) (u n) (r n)) (v : ℂ) :
    Tendsto (fun n => scaled (F n) (u n) v) atTop (𝓝 v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [scaled]
  have he : Tendsto (fun n => ‖v/(r n:ℂ)‖) atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := ‖v‖)).div_atTop hr).congr'
    filter_upwards [hd] with n hn
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn.positive]
  have hh : Tendsto (fun n => ratio (rescale (F n) (u n) (r n)) (v/r n)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := he.const_mul 4
    rw [mul_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [hd,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with n hn hc
    exact ratio_estimate hn.schlicht hc.le
  have ht := (tendsto_const_nhds (x := v)).div hh one_ne_zero
  rw [div_one] at ht
  exact ht.congr' (hd.mono fun _ hn => (scaled_eq hn hv).symm)

def quotient (f : ℂ → ℂ) (z v : ℂ) :=
  (f (z+v) - f z) / (f (z+1) - f z)

/-- The absolute scale may collapse, even faster than any power of the radius. -/
theorem reading {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hd : ∀ᶠ n in atTop, Disk (F n) (u n) (r n)) (v : ℂ) :
    Tendsto (fun n => quotient (F n) (u n) v) atTop (𝓝 v) := by
  have he := (flat hr hd v).div (flat hr hd 1) one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [hd] with n hn
  rw [Pi.div_apply,scaled,scaled,div_div_div_cancel_right₀ hn.regular,quotient]

end LeanLibrary.OutgoingRigidity
