module

public import LeanLibrary.ComplexDynamics.BoundedTransfer.Result

/-! A diverging signed digit with finite tail and arbitrary prefix. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockWindow

open LeanLibrary.TraceBarrier LeanLibrary.BoundedTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ}

theorem join (L W : List ℤ) : fractions (L ++ W) = fractions L ∘ fractions W := by
  induction L with
  | nil => simp [fractions]
  | cons m L ih => simp [fractions,ih,Function.comp_assoc]

theorem real_normal (hw : Valid L) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧ b.im = 0 ∧ ∀ z ∈ ball (0:ℂ) 1,
      fractions L z = offset L + kernel b z/(size L:ℂ)^2 := by
  obtain ⟨b,hb,h⟩ := BlockFraction.normal hw
  refine ⟨b,hb,?_,h⟩
  let z := (ratio [2] : ℂ)
  have hz : z ∈ ball (0:ℂ) 1 := BlockFraction.center_inside (by simp [Valid])
  have hx : (fractions L z).im = 0 := by
    have he := BlockFraction.center (L ++ [2])
    rw [join,comp_apply,BlockFraction.center] at he
    change (fractions L (ratio [2])).im = _
    rw [he];simp
  have hh : kernel b z = (fractions L z-offset L)*(size L:ℂ)^2 := by
    rw [h _ hz,add_sub_cancel_left,div_mul_cancel₀ _ (pow_ne_zero _ (size_ne L))]
  have hi : (kernel b z).im = 0 := by
    rw [hh,sq];simp [hx,offset]
  have hz' : z = 1/2 := by norm_num [z,ratio]
  rw [kernel,div_im,← sub_div,div_eq_zero_iff] at hi
  rcases hi with hi|hi
  · rw [hz'] at hi
    norm_num [div_eq_mul_inv] at hi
    linarith
  exact False.elim ((normSq_pos.mpr (safe hb hz)).ne' hi)

def window (L : List ℤ) (m : ℤ) := fractions L ∘ fraction m

theorem at_tail (L : List ℤ) (m : ℤ) (W : List ℤ) :
    window L m (offset W) = offset (L ++ m::W) := by
  unfold window offset
  rw [← BlockFraction.center (L ++ m::W),join,comp_apply,fractions,comp_apply,comp_apply,BlockFraction.center]

theorem formula (hw : Valid L) (m : ℤ) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧ b.im = 0 ∧ ∀ z, 1 < ‖(m:ℂ)-z‖ →
      window L m z = offset L + ((m:ℂ)-b-z)⁻¹ / (size L:ℂ)^2 := by
  obtain ⟨b,hb,hi,h⟩ := real_normal hw
  refine ⟨b,hb,hi,?_⟩
  intro z hz
  have hv : fraction m z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,fraction,norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  rw [window,comp_apply,h _ hv,kernel,fraction,sub_right_comm (m:ℂ) b z]
  have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
  rw [← div_eq_mul_inv,← div_self hn,← sub_div,div_div_eq_mul_div,inv_mul_cancel₀ hn,one_div]

end LeanLibrary.BlockWindow
