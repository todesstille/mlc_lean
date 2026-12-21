module

public import LeanLibrary.ComplexDynamics.RotationOutlet.Angle

/-! RotationOutlet — Cone. -/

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

theorem abs_cast (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem cone (hn : a ≠ 0) (h : ‖a⁻¹+(k:ℂ)‖ ≤ T) (hk : 2*T < |(k:ℝ)|) :
    sector a ∧ ‖phase k.natAbs a‖ ≤ T := by
  have hr := (abs_re_le_norm _).trans h
  have hi := (abs_im_le_norm _).trans h
  rw [add_re,intCast_re] at hr
  rw [add_im,intCast_im,add_zero] at hi
  have hu : 0 < normSq a := normSq_pos.mpr hn
  have hs : |a⁻¹.im| ≤ |a⁻¹.re| := by
    have hh := abs_sub (a⁻¹.re+(k:ℝ)) a⁻¹.re
    rw [add_sub_cancel_left] at hh
    linarith
  rw [inv_im,inv_re,abs_div,abs_div,abs_neg,abs_of_pos hu] at hs
  refine ⟨⟨hn,(div_le_div_iff_of_pos_right hu).mp hs⟩,?_⟩
  rcases le_total 0 (k:ℝ) with hp|hp
  · have hh : (k.natAbs:ℂ) = (k:ℂ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg (show 0 ≤ k by exact_mod_cast hp)]
    rw [abs_of_nonneg hp] at hk
    have hl : ¬ 0 < a.re := by
      intro hx
      have hh : 0 < a⁻¹.re := by rw [inv_re];exact div_pos hx hu
      linarith [(abs_le.mp hr).2]
    rwa [phase,ite_eq_right hl,hh,add_comm]
  have hh : (k.natAbs:ℂ) = -(k:ℂ) := by
    have hx : (k.natAbs:ℤ) = -k := by rw [Int.natCast_natAbs,abs_of_nonpos (by exact_mod_cast hp)]
    rw [← Int.cast_natCast,hx,Int.cast_neg]
  rw [abs_of_nonpos hp] at hk
  have hl : 0 < a.re := by
    by_contra! hle
    have hh : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg hle hu.le
    linarith [(abs_le.mp hr).1]
  rw [phase,ite_eq_left hl,hh,show -(k:ℂ)-a⁻¹ = -(a⁻¹+k) by ring,norm_neg]
  exact h

theorem shift (h : ‖phase k.natAbs a‖ ≤ T) (hj : 16*j ≤ k.natAbs) :
    ‖phase (k.natAbs-16*j) a+16*j‖ ≤ T := by
  have he : phase (k.natAbs-16*j) a+16*j = phase k.natAbs a := by
    unfold phase
    rw [Nat.cast_sub hj]
    push_cast
    split <;> ring
  rwa [he]

end LeanLibrary.RotationOutlet
