module

public import LeanLibrary.ComplexDynamics.AbelSampling.Unique

/-! A half-plane exhaustion adapted to long vertical strips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSampling

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {f g : ℂ → ℂ} {z w c : ℂ} {x r R B : ℝ} {n N : ℕ}

/-- The strip need only contain the image of this smaller half-plane. -/
def slab (n : ℕ) := {z : ℂ | 0 < z.re ∧ z.re < (n:ℝ)+1}

def cap (n : ℕ) (z : ℂ) := (n+1 : ℂ) * (z / (z+(n+1)))
def undoCap (n : ℕ) (z : ℂ) := z / (1 - z * ↑(((n:ℝ)+1)⁻¹))

theorem cap_denom (n : ℕ) (hz : z ∈ right) : z + ((n:ℂ)+1) ≠ 0 := by
  simpa only [ofReal_add,ofReal_natCast,ofReal_one] using
    node_denom (by positivity : 0 < (n:ℝ)+1) hz

theorem cap_analytic (n : ℕ) : AnalyticOnNhd ℂ (cap n) right :=
  fun _ hz => analyticAt_const.fun_mul (analyticAt_id.fun_div
    (analyticAt_id.fun_add analyticAt_const) (cap_denom n hz))

theorem cap_maps (n : ℕ) : MapsTo (cap n) right (slab n) := by
  intro z hz
  have hn := normSq_pos.mpr (cap_denom n hz)
  change 0 < z.re at hz
  have hp : 0 < (n:ℝ) + 1 := by positivity
  have he : (cap n z).re = (n+1:ℝ) *
      ((normSq z + ((n:ℝ)+1)*z.re) / normSq (z+(n+1))) := by
    rw [cap, mul_re, div_re, ← add_div,normSq_apply z]
    simp only [add_re,add_im,natCast_re,natCast_im,one_re,one_im]
    ring
  have hh : normSq z + ((n:ℝ)+1)*z.re < normSq (z+(n+1)) := by
    rw [normSq_apply,normSq_apply]
    simp
    nlinarith [mul_pos hp hz]
  change 0 < (cap n z).re ∧ (cap n z).re < (n:ℝ)+1
  rw [he]
  have := Complex.normSq_nonneg z
  exact ⟨by positivity, mul_lt_of_lt_one_right hp ((div_lt_one hn).mpr hh)⟩

theorem cap_right {n : ℕ} (h : 1 - z * ↑(((n:ℝ)+1)⁻¹) ≠ 0) :
    cap n (undoCap n z) = z := by
  have hx : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
  rw [cap,undoCap]
  push_cast at h ⊢
  have he : z / (1-z*((n:ℂ)+1)⁻¹) + (n+1) = (n+1) / (1-z*((n:ℂ)+1)⁻¹) := by
    rw [add_comm, add_div' _ _ _ h]
    congr 1
    field_simp
    ring
  rw [he, div_div_div_cancel_right₀ h, mul_div_cancel₀ _ hx]

theorem cap_limit {p : ℕ → ℂ} {s : ℕ → ℕ} (hs : StrictMono s) (hp : Tendsto p atTop (𝓝 z)) :
    Tendsto (fun n => undoCap (s n) (p n)) atTop (𝓝 z) ∧
    ∀ᶠ n in atTop, cap (s n) (undoCap (s n) (p n)) = p n := by
  have ht : Tendsto (fun n => (s n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)
  have hc : Tendsto (fun n => (↑(((s n:ℝ)+1)⁻¹):ℂ)) atTop (𝓝 0) := by
    simpa only [ofReal_zero] using! (continuous_ofReal.tendsto 0).comp ht.inv_tendsto_atTop
  have hd : Tendsto (fun n => 1 - p n * ↑(((s n:ℝ)+1)⁻¹)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using! (tendsto_const_nhds (x := (1:ℂ))).sub (hp.mul hc)
  refine ⟨?_,(hd.eventually (eventually_ne_nhds one_ne_zero)).mono (fun _ h => cap_right h)⟩
  simpa only [div_one] using! hp.div hd one_ne_zero

end LeanLibrary.AbelSampling
