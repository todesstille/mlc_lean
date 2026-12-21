module

public import LeanLibrary.ComplexDynamics.OutgoingStripDisk.Scale

public import LeanLibrary.ComplexDynamics.ExteriorTower.Result

/-! OutgoingStripDisk — Zone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingStripDisk

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

def zone (j : ℕ) := closedBall (-(16*(j:ℂ))) (4*(j:ℝ))

theorem location (ht : t ∈ zone j) :
    t.re ≤ -12*(j:ℝ) ∧ ‖t+16*j‖ ≤ 4*(j:ℝ) := by
  have hh := mem_closedBall.mp ht
  rw [dist_eq_norm,sub_neg_eq_add] at hh
  have he := (re_le_norm _).trans hh
  norm_num [mul_re] at he
  exact ⟨by linarith,hh⟩

theorem band_depth (ht : t ∈ zone j) (hj : C < 4*(j:ℝ)) :
    1+(m:ℝ)+8*j < (angle m t)⁻¹.re-C+1 := by
  rw [angle,inv_inv,sub_re,natCast_re]
  linarith [(location ht).1]

theorem samples :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ f ∈ baseClass, ∀ t ∈ zone j,
      ‖shot f m t - t‖ ≤ (j:ℝ)/100 ∧ ‖shot f (m+j) (t+j) - (t+j)‖ ≤ (j:ℝ)/100 := by
  have ht : Tendsto (fun j : ℕ => 16*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually far_disk] with j hj
  obtain ⟨hp,hh⟩ := hj
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop N] with m hm
  intro f hf t ht
  have h₁ : t ∈ closedBall (-Complex.ofReal (16*(j:ℝ))) (16*(j:ℝ)/2) := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    push_cast
    linarith [(location ht).2,Nat.cast_nonneg (α := ℝ) j]
  have h₂ : t+j ∈ closedBall (-Complex.ofReal (16*(j:ℝ))) (16*(j:ℝ)/2) := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    push_cast
    rw [add_right_comm]
    have he := norm_add_le (t+16*j) (j:ℂ)
    rw [norm_natCast] at he
    linarith [(location ht).2,Nat.cast_nonneg (α := ℝ) j]
  have hle : 16*(j:ℝ)/10^4 ≤ (j:ℝ)/100 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨(hN m hm f hf t h₁).2.2.2.trans hle,
    (hN (m+j) (by omega) f hf _ h₂).2.2.2.trans hle⟩

end LeanLibrary.OutgoingStripDisk
