module

public import LeanLibrary.ComplexDynamics.RealPassage.Telescope

/-! RealPassage — Residual. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

def residual (b x : ℝ) := -arctan (b/x) / b + log (x^2 + b^2) / 2

def limitTime (x : ℝ) := -x⁻¹ + log (x^2) / 2

theorem crossing (hb : 0 < b) (hx : x < 0) (hy : 0 < y) :
    time b y - time b x = π/b + residual b y - residual b x := by
  have hp := arctan_inv_of_pos (div_pos hb hy)
  have hn := arctan_inv_of_neg (div_neg_of_pos_of_neg hb hx)
  rw [inv_div] at hp hn
  rw [time,time,hp,hn,residual,residual]
  ring

theorem limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hb : ∀ᶠ i in l, 0 < u i)
    (hv : Tendsto v l (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun i => residual (u i) (v i)) l (𝓝 (limitTime x)) := by
  have hd : Tendsto (fun i => u i / v i) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [Pi.div_def] using hu.div hv hx,?_⟩
    filter_upwards [hb,hv.eventually_ne hx] with i hi hi'
    exact div_ne_zero hi.ne' hi'
  have ha : Tendsto (fun t : ℝ => arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hasDerivAt_arctan 0).tendsto_slope_zero
  have hp := ((hv.pow 2).add (hu.pow 2))
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hp
  have hc := (((ha.comp hd).div hv hx).neg).add ((hp.log (pow_ne_zero 2 hx)).div_const 2)
  rw [one_div] at hc
  apply hc.congr'
  filter_upwards [hb,hv.eventually_ne hx] with i hi hi'
  change -(arctan (u i / v i) / (u i / v i) / v i) + _ = _
  rw [residual,neg_div,div_div,div_mul_cancel₀ _ hi']

end LeanLibrary.RealPassage
