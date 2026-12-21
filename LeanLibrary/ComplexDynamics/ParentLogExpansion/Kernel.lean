module

public import LeanLibrary.ComplexDynamics.PhysicalDiskTower.Result

/-! Parts I and II. The complex quadratic error for every finite signed block. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentLogExpansion

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

/-- Only the norm of the Möbius coefficient is used. -/
theorem kernel_error (hb : ‖b‖ ≤ 1) (hy : ‖y‖ ≤ 1/2) :
    ‖kernel b y‖ ≤ 2*‖y‖ ∧ ‖kernel b y-y‖ ≤ 2*‖y‖^2 := by
  have hh : ‖b*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hd : 1/2 ≤ ‖1-b*y‖ := by
    linarith [norm_sub_norm_le (1:ℂ) (b*y),norm_one (α := ℂ)]
  have hp : 0 < ‖1-b*y‖ := by linarith
  have he : ‖kernel b y‖ ≤ 2*‖y‖ := by
    rw [kernel,norm_div,div_le_iff₀ hp]
    nlinarith [norm_nonneg y]
  refine ⟨he,?_⟩
  have heq : kernel b y - y = kernel b y * (b*y) := by
    have hu := norm_pos_iff.mp hp
    unfold kernel
    linear_combination div_mul_cancel₀ y hu
  rw [heq,norm_mul,sq,← mul_assoc]
  exact mul_le_mul he hh (norm_nonneg _) (by positivity)

def error (δ : ℝ) := 8+lossR δ

theorem error_ge (hd : 0 < δ) : 8 ≤ error δ := by
  have : 0 ≤ lossR δ := by unfold lossR; positivity
  unfold error;linarith

theorem substitution (hg : RotationInverse.Branch f g δ) (hd : δ ≤ 1/100)
    (hu : u ∈ ball 0 (targetR δ)) (hb : ‖b‖ ≤ 1) :
    ‖kernel b (g u)‖ ≤ 4*‖u‖ ∧ ‖kernel b (g u)+u‖ ≤ error δ*‖u‖^2 := by
  have hm := mem_ball_zero_iff.mp ((inverse_data hg).1 hu)
  have he := hg.small _ hu
  obtain ⟨h₁,h₂⟩ := kernel_error hb (by linarith : ‖g u‖ ≤ 1/2)
  have hh := hg.value _ hu
  have hs : ‖g u‖^2 ≤ (2*‖u‖)^2 := by gcongr
  refine ⟨by linarith,?_⟩
  have hsub := norm_add_le (kernel b (g u)-g u) (g u + u)
  rw [← add_assoc,sub_add_cancel] at hsub
  unfold error
  nlinarith

end LeanLibrary.ParentLogExpansion
