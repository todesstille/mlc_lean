module

public import LeanLibrary.ComplexDynamics.FixedDepth.Result

/-! A uniform bound on the imaginary part of the reciprocal rotation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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

/-- The excluded region below a marked real point. -/
def Deep (r : ℝ) (z : ℂ) := z.im < -(lossR r * ‖z‖^2)

theorem loss_pos (hr : 0 < r) : 0 < lossR r := by unfold lossR;positivity

theorem deep_nonzero (h : Deep r z) : z ≠ 0 := by
  rintro rfl
  simp [Deep] at h

theorem deep_im (hr : 0 < r) (hz : Deep r z) : z.im < 0 := by
  exact lt_of_lt_of_le hz (neg_nonpos.mpr (mul_nonneg (loss_pos hr).le (sq_nonneg _)))

theorem deep_iff (hz : z ≠ 0) : Deep r z ↔ lossR r < z⁻¹.im := by
  rw [Deep,inv_im,lt_div_iff₀ (normSq_pos.mpr hz),normSq_eq_norm_sq]
  constructor <;> intro h <;> linarith

theorem deep_segment (hr : 0 < r) (hz : Deep r z) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Deep r (t*z) := by
  have he := mul_lt_mul_of_pos_left hz ht.1
  rw [Deep,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,norm_mul,Complex.norm_of_nonneg ht.1.le,mul_pow]
  have hl := loss_pos hr
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.1.le ht.2 (by decide : (2:ℕ) ≠ 0))
    (mul_nonneg hl.le (sq_nonneg ‖z‖))]

theorem inside (h : Occurs c (turn u)) (hu : 0 < u.im) :
    c ∈ interior mandelbrotSet := by
  obtain ⟨x,n,hn,hfix,he⟩ := h
  have ha := mem_ball_zero_iff.mp (turn_inside hu)
  rw [← he] at ha
  exact locus_interior _ ⟨x,attracts_minimal hn hfix ha⟩

theorem reflected (hz : Deep r z) (hu : ‖u+z‖ ≤ lossR r * ‖z‖^2) :
    0 < u.im := by
  have hl := (abs_le.mp ((abs_im_le_norm (u+z)).trans hu)).1
  rw [add_im] at hl
  unfold Deep at hz
  linarith

theorem inward (d : Model F Ω r α) (hz : z ∈ ball (0:ℂ) (targetR r)) (hd : Deep r z) :
    param (α z) ∈ interior mandelbrotSet := by
  obtain ⟨ha,hb,hc,he⟩ := beta_data d.angles d.disk.holomorphic
  have hp := d.angles.pos
  have hu := mem_ball_zero_iff.mp hz
  unfold targetR scaleR at hu
  have h : MinusJet (betaFamily F) r := ⟨hp,ha,hb,hc,he⟩
  have hx : z ∈ ball (0:ℂ) (scaleR r) := mem_ball_zero_iff.mpr (by unfold scaleR;linarith)
  have hy := jet_value h (fun _ hz => jet_deviation h (fun _ hw => jet_second h hw) hz) hx
  apply inside (d.second_occurs (mem_ball_zero_iff.mpr (by linarith))
    (by linarith [d.angles.small]) (deep_nonzero hd))
  apply reflected hd
  refine hy.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact div_le_div_of_nonneg_right (by norm_num) hp.le

end LeanLibrary.ReturnAltitude
