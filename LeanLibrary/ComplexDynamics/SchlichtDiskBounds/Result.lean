module

public import LeanLibrary.ComplexDynamics.SchlichtDiskBounds.Ratio

/-! SchlichtDiskBounds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtDiskBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {a x y z : ℂ} {r t s : ℝ}

theorem Disk.chord (h : Disk f a r) (hx : dist x a ≤ r/8) (hy : dist y a ≤ r/8) :
    ‖deriv f a‖ * dist x y /68 ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ 68 * ‖deriv f a‖ * dist x y := by
  have hr := h.pos
  have hb : ball y (r/2) ⊆ ball a r := by
    intro w hw
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w y a]
  have hg : Disk f y (r/2) := ⟨by positivity,h.analytic.mono hb,h.injective.mono hb⟩
  have hd : dist x y ≤ r/2/2 := by linarith [dist_triangle_right x y a]
  obtain ⟨hl,hu⟩ := hg.radial hd
  obtain ⟨h₁,h₂,_⟩ := h.ratio (show dist y a ≤ r/2 by linarith)
  rw [le_div_iff₀ h.center] at h₁
  rw [div_le_iff₀ h.center] at h₂
  have hn := dist_nonneg (x := x) (y := y)
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hn]
  · linarith [mul_le_mul_of_nonneg_right h₂ hn]

theorem Disk.norm_chord (h : Disk f 0 r) (hx : ‖x‖ ≤ r/8) (hy : ‖y‖ ≤ r/8) :
    ‖deriv f 0‖ * ‖x-y‖ / 68 ≤ ‖f x - f y‖ ∧
    ‖f x-f y‖ ≤ 68 * ‖deriv f 0‖ * ‖x-y‖ := by
  rw [← dist_eq_norm,← dist_eq_norm]
  exact h.chord (by rwa [dist_zero_right]) (by rwa [dist_zero_right])

end LeanLibrary.SchlichtDiskBounds
