module

public import LeanLibrary.ComplexDynamics.OutgoingStripDisk.Zone

public import LeanLibrary.ComplexDynamics.ExteriorTower.Result

/-! OutgoingStripDisk — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingStripDisk

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

structure Covered (f U : ℂ → ℂ) (j m : ℕ) (t : ℂ) : Prop where
  positive : 0 < (j:ℝ)
  disk : Disk (plane f U) (center m) (8*(j:ℝ))
  mark : ‖plane f U (center m)-t‖ ≤ (j:ℝ)/100
  lower : 1/2 ≤ ‖deriv (plane f U) (center m)‖
  upper : ‖deriv (plane f U) (center m)‖ ≤ 5
  covers : closedBall t ((j:ℝ)/2) ⊆ plane f U '' ball (center m) (8*(j:ℝ))

theorem Covered.enter (h : Covered f U j m t) (hf : f ∈ baseClass)
    (hz : ‖reciprocal f z-t‖ ≤ (j:ℝ)/2) :
    ∃ w ∈ ball (center m) (8*(j:ℝ)), U w = z ∧
      ‖w-center m‖ ≤ 8*(‖reciprocal f z-t‖+(j:ℝ)/100) := by
  obtain ⟨w,hw,he⟩ := h.covers (mem_closedBall_iff_norm.mpr hz)
  refine ⟨w,hw,injective hf he,?_⟩
  have hh := (h.disk.bounds hw).1
  rw [he] at hh
  have ht := norm_sub_le_norm_sub_add_norm_sub (reciprocal f z) t (plane f U (center m))
  rw [norm_sub_rev t] at ht
  linarith [h.mark,mul_le_mul_of_nonneg_left h.lower (norm_nonneg (w-center m))]

theorem coverage (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ f ∈ baseClass, ∀ t ∈ zone j, ∀ U,
      Normalized f (angle m t) ((angle m t)⁻¹.re-C+1) U →
      Covered f U j m t ∧
      ∀ w ∈ ball (center m) (8*(j:ℝ)), 1 < w.re ∧ w.re < (angle m t)⁻¹.re-C+1 := by
  filter_upwards [samples,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 0 C))] with j hj h
  obtain ⟨hp,hc⟩ := max_lt_iff.mp h
  filter_upwards [hj,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (8*(j:ℝ)))] with m h₀ hm
  intro f hf t ht U hu
  have hb := band_depth (m := m) ht (show C < 4*(j:ℝ) by linarith)
  have d := disk hf hu hp hm hb
  obtain ⟨h₁,h₂⟩ := h₀ f hf t ht
  have he : angle (m+j) (t+j) = angle m t := by
    unfold angle
    rw [Nat.cast_add,add_sub_add_right_eq_sub]
  have h₃ : ‖plane f U (center m)-t‖ ≤ (j:ℝ)/100 := by
    rw [plane,comp_apply,marked hu (by linarith)]
    exact h₁
  have h₄ : ‖plane f U (center (m+j))-(t+j)‖ ≤ (j:ℝ)/100 := by
    rw [plane,comp_apply,marked hu (by rw [Nat.cast_add];linarith)]
    rwa [shot,he] at h₂
  obtain ⟨hd,hd'⟩ := scale d hp h₃ h₄
  refine ⟨⟨hp,d,h₃,hd,hd',fill d hp h₃ h₄⟩,?_⟩
  intro w hw
  have hl := (abs_re_le_norm (w-center m)).trans_lt (mem_ball_iff_norm.mp hw)
  simp only [sub_re,center,add_re,one_re,natCast_re] at hl
  obtain ⟨hl,hr⟩ := abs_lt.mp hl
  constructor <;> linarith

end LeanLibrary.OutgoingStripDisk
