module

public import LeanLibrary.ComplexDynamics.AttractingSector.Inverse

/-! A marked inverse Fatou coordinate on the full closed right half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

variable {j : ℂ → ℂ}

theorem left (hg : Tilted f g) (hj : Inverse g j) (hz : z ∈ sector) (hw : g z ∈ target) :
    j (g z) = z := sector_inj hg (hj.maps hw) hz (hj.right hw)

theorem one_mem : (1:ℂ) ∈ target := by simp [target]

theorem normalize (hg : Tilted f g) (hj : Inverse g j) : j 1 = 27 :=
  sector_inj hg (hj.maps one_mem) (Or.inl (vertex _)) ((hj.right one_mem).trans hg.marked.symm)

theorem inverse_inj (hj : Inverse g j) : InjOn j target :=
  fun _ hz _ hw he => (hj.right hz).symm.trans ((congrArg g he).trans (hj.right hw))

theorem sector_step (hf : f ∈ baseClass) (hg : Tilted f g) (hz : z ∈ sector) :
    F f z ∈ sector ∧ g (F f z) = g z + 1 := by
  have hh {e : ℂ} (he : Direction e) (hw : z ∈ wing e) :
      F f z ∈ wing e ∧ g (F f z) = g z + 1 := by
    have hu := deep_inside _ (wing_deep he hw)
    have hv : 12.5 < (z * conj e).re := hu
    have hx := (ExteriorStep.advance hf he hv.le).1
    change (27 * conj e).re ≤ (z * conj e).re at hw
    exact ⟨show (27 * conj e).re ≤ (F f z * conj e).re by linarith,(hg.abel he).map_apply hu⟩
  rcases hz with h|h
  · have hm := hh upper_direction h
    exact ⟨Or.inl hm.1,hm.2⟩
  · have hm := hh lower_direction h
    exact ⟨Or.inr hm.1,hm.2⟩

theorem translate (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hw : w ∈ target) : F f (j w) = j (w+1) := by
  have h : w + 1 ∈ target := by
    change 1 ≤ w.re at hw
    change 1 ≤ (w+1).re
    rw [add_re,one_re];linarith
  obtain ⟨hm,he⟩ := sector_step hf hg (hj.maps hw)
  exact sector_inj hg hm (hj.maps h) (by rw [he,hj.right hw,hj.right h])

theorem inverse_size (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    ‖deriv j w‖ ≤ 1 / 0.056 := by
  have hl : 0.056 ≤ ‖deriv g (j w)‖ := by
    rcases hj.maps hw with h|h
    · exact (hg.size upper_direction (wing_deep upper_direction h)).1
    · exact (hg.size lower_direction (wing_deep lower_direction h)).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.056)]
  exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_eq (by
    rw [← norm_mul,hj.derivative w hw,norm_one])

theorem inverse_chord (hg : Tilted f g) (hj : Inverse g j) (hz : z ∈ target) (hw : w ∈ target) :
    ‖j z - j w‖ ≤ 1 / 0.056 * ‖z-w‖ :=
  target_convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hj.analytic z hz).differentiableAt) (fun _ hz => inverse_size hg hj hz) hw hz

theorem critical_window (hg : Tilted f g) (hj : Inverse g j)
    (hw : w ∈ target) (hr : w.re ≤ 2) (hi : |w.im| ≤ 13) : ‖j w - 27‖ < 233 := by
  have hh := inverse_chord hg hj hw one_mem
  rw [normalize hg hj] at hh
  have hv : ‖w-1‖^2 ≤ 170 := by
    change 1 ≤ w.re at hw
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
    rw [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,one_re,one_im]
    nlinarith
  have hn : ‖w-1‖ < 13.04 := by nlinarith
  linarith

theorem marked_half_plane (hf : f ∈ baseClass) :
    ∃ g j, Tilted f g ∧ Inverse g j ∧ j 1 = 27 ∧ InjOn j target ∧
      (∀ w ∈ target, F f (j w) = j (w+1)) ∧
      (∀ z ∈ target, ∀ w ∈ target, ‖j z - j w‖ ≤ 1 / 0.056 * ‖z-w‖) ∧
      (∀ w ∈ target, w.re ≤ 2 → |w.im| ≤ 13 → ‖j w - 27‖ < 233) := by
  obtain ⟨g,hg⟩ := exists_tilted hf
  obtain ⟨j,hj⟩ := inverse_exists hf hg
  exact ⟨g,j,hg,hj,normalize hg hj,inverse_inj hj,fun _ hw => translate hf hg hj hw,
    fun _ hz _ hw => inverse_chord hg hj hz hw,fun _ hw => critical_window hg hj hw⟩

end LeanLibrary.AttractingSector
