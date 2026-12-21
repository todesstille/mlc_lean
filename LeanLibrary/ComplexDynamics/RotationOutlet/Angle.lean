module

public import LeanLibrary.ComplexDynamics.SignedOutgoing.Result

/-! Uniform outgoing disks in the final physical rotation coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationOutlet

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

open LeanLibrary.OutgoingStripDisk
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SignedOrbit
open LeanLibrary.FamilyReturn LeanLibrary.CoherentPanel LeanLibrary.ExteriorCylinder
open LeanLibrary.SignedFatouSheet LeanLibrary.LiftSeam LeanLibrary.SheetVertex
open scoped ComplexConjugate
variable {d : Profile} {μ δ : ℝ} {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.MovingFlight LeanLibrary.PetalExtension LeanLibrary.PetalSaturation
variable {F : ℂ → ℂ → ℂ} {A X : ℂ → ℂ} {Ω : ℂ → Set ℂ} {S : Set ℂ} {p : ℂ}

open LeanLibrary.SignedOutgoing
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.LiftedFamily
open LeanLibrary.RotationInverse LeanLibrary.SignedOutgoing
variable {r K T : ℝ} {k : ℤ} {α : ℂ → ℂ}

theorem reciprocal_pair {b g : ℂ → ℂ} (e : Branch b g r)
    (hz : z ∈ ball (0:ℂ) (targetR r)) (hn : z ≠ 0) :
    g z ≠ 0 ∧ ‖(g z)⁻¹+z⁻¹‖ ≤ 2*lossR r := by
  have hr := e.pos
  have hl : 0 < lossR r := by unfold lossR;positivity
  have hu : lossR r*‖z‖ ≤ 1/2 := by
    have hh := mem_ball_zero_iff.mp hz
    unfold targetR scaleR at hh
    rw [lossR,div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith
  have hd := e.value z hz
  have he : ‖z‖/2 ≤ ‖g z‖ := by
    have h := norm_sub_le (g z+z) (g z)
    rw [add_sub_cancel_left] at h
    nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg z)]
  have hp := norm_pos_iff.mpr hn
  have hm : 0 < ‖g z‖ := by linarith
  have hi := norm_pos_iff.mp hm
  refine ⟨hi,?_⟩
  have hid : (g z)⁻¹+z⁻¹ = (g z+z)/(g z*z) := by field_simp;ring
  rw [hid,norm_div,norm_mul,div_le_iff₀ (by positivity)]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hl.le) hp.le])

theorem last_angle (e : Model F Ω r α) (hz : z ∈ ball (0:ℂ) (targetR r))
    (hn : z ≠ 0) (hk : ‖(k:ℂ)-z⁻¹‖ ≤ T) :
    chi F r z ∈ ball (0:ℂ) (r/2) ∧ chi F r z ≠ 0 ∧
    ‖(chi F r z)⁻¹+(k:ℂ)‖ ≤ T+2*lossR r := by
  obtain ⟨h,h'⟩ := reciprocal_pair e.inverse hz hn
  refine ⟨?_,h,?_⟩
  · have hh := e.inverse.small z hz
    have ht := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff]
    unfold targetR scaleR at ht
    linarith [e.angles.pos]
  rw [show (chi F r z)⁻¹+(k:ℂ) = (k-z⁻¹)+((chi F r z)⁻¹+z⁻¹) by ring]
  exact (norm_add_le _ _).trans (add_le_add hk h')

end LeanLibrary.RotationOutlet
