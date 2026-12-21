module

public import LeanLibrary.ComplexDynamics.OutgoingStripDisk.Samples

public import LeanLibrary.ComplexDynamics.ExteriorTower.Result

/-! OutgoingStripDisk — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingStripDisk

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

theorem scale (d : Disk U (center m) (8*(j:ℝ))) (hj : 0 < (j:ℝ))
    (h₁ : ‖U (center m)-t‖ ≤ (j:ℝ)/100)
    (h₂ : ‖U (center (m+j))-(t+j)‖ ≤ (j:ℝ)/100) :
    1/2 ≤ ‖deriv U (center m)‖ ∧ ‖deriv U (center m)‖ ≤ 5 := by
  have he : ‖center (m+j)-center m‖ = (j:ℝ) := by
    rw [show center (m+j)-center m = (j:ℂ) by unfold center;push_cast;ring,norm_natCast]
  have h₃ : ‖U (center (m+j))-U (center m)-(j:ℂ)‖ ≤ (j:ℝ)/50 := by
    rw [show U (center (m+j))-U (center m)-(j:ℂ) =
      (U (center (m+j))-(t+j))-(U (center m)-t) by ring]
    exact (norm_sub_le_of_le h₂ h₁).trans (by linarith)
  have he' := abs_norm_sub_norm_le (U (center (m+j))-U (center m)) (j:ℂ)
  rw [norm_natCast] at he'
  have ht := abs_le.mp (he'.trans h₃)
  have hh : center (m+j) ∈ ball (center m) (8*(j:ℝ)) :=
    mem_ball_iff_norm.mpr (he.trans_lt (by linarith))
  have hb := d.bounds hh
  rw [he,show (j:ℝ)/(8*j) = 1/8 by field_simp] at hb
  exact ⟨le_of_mul_le_mul_left (by linarith [hb.2]) hj,
    le_of_mul_le_mul_left (by linarith [hb.1]) hj⟩

/-- Two integer readings control an entire complex disk. -/
theorem fill (d : Disk U (center m) (8*(j:ℝ))) (hj : 0 < (j:ℝ))
    (h₁ : ‖U (center m)-t‖ ≤ (j:ℝ)/100)
    (h₂ : ‖U (center (m+j))-(t+j)‖ ≤ (j:ℝ)/100) :
    closedBall t ((j:ℝ)/2) ⊆ U '' ball (center m) (8*(j:ℝ)) := by
  apply Subset.trans _ (d.cover (scale d hj h₁ h₂).1)
  intro w hw
  rw [mem_ball]
  rw [← dist_eq_norm] at h₁
  linarith [mem_closedBall.mp hw,dist_triangle_right w (U (center m)) t]

end LeanLibrary.OutgoingStripDisk
