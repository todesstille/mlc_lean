module

public import LeanLibrary.ComplexDynamics.BlockWindow.Frame

/-! BlockWindow — Scale. -/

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

theorem Frame.subtract (h : Frame L m b) (hx : 1 < ‖(m:ℂ)-x‖)
    (hy : 1 < ‖(m:ℂ)-y‖) :
    (window L m x - window L m y) *
      (((m:ℂ)-b-x)*((m:ℂ)-b-y)*(size L:ℂ)^2) = x-y := by
  rw [h.value x hx,h.value y hy,add_sub_add_left_eq_sub,← sub_div]
  have hx' := h.nonzero hx
  have hy' := h.nonzero hy
  have hn := size_ne L
  generalize he : (m:ℂ)-b-x = X at hx' ⊢
  generalize he' : (m:ℂ)-b-y = Y at hy' ⊢
  field_simp
  rw [← he,← he']
  ring

theorem Frame.scale (h : Frame L m b) (hm : 2 ≤ |(m:ℝ)|) (hw : Valid W)
    (hx : 1 < ‖(m:ℂ)-x‖) :
    dist (window L m x) (offset (L ++ m::W)) * (size (L ++ m::W):ℝ)^2 *
        ‖(m:ℂ)-b-x‖ =
      dist x (offset W) * (size W:ℝ)^2 * ‖(m:ℂ)-b-offset W‖ := by
  have hd := congrArg norm (h.subtract hx (gap hm (center_inside hw)))
  simp only [norm_mul,norm_pow,norm_natCast] at hd
  rw [dist_eq_norm,dist_eq_norm,← at_tail,h.order_sq hm hw]
  unfold offset
  rw [← hd]
  ring

theorem far (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|) (hx : ‖x‖ ≤ C) :
    1 < ‖(m:ℂ)-x‖ := by
  have he := norm_sub_norm_le (m:ℂ) x
  rw [norm_intCast] at he
  linarith

theorem Frame.pole (h : Frame L m b) (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖(m:ℂ)-b-x‖ ≤ 2*‖(m:ℂ)-b-y‖ := by
  have hl := norm_sub_norm_le (m:ℂ) b
  rw [norm_intCast] at hl
  linarith [norm_sub_le ((m:ℂ)-b) x,norm_sub_norm_le ((m:ℂ)-b) y,h.small]

theorem Frame.radius (h : Frame L m b) (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|)
    (hw : Valid W) (hx : ‖x‖ ≤ C) :
    window L m x ∈ ball (offset (L ++ m::W))
      (5*C*(size W:ℝ)^2 / (size (L ++ m::W):ℝ)^2) := by
  have hy : ‖offset W‖ < 1 := mem_ball_zero_iff.mp (center_inside hw)
  have he := far hC hm hx
  have hd : dist x (offset W) ≤ 2*C := by
    rw [dist_eq_norm]
    linarith [norm_sub_le x (offset W)]
  have hp := norm_pos_iff.mpr (h.nonzero he)
  have hq := size_pos W
  rw [mem_ball,lt_div_iff₀ (pow_pos (size_pos _) _),← mul_lt_mul_iff_left₀ hp,
    h.scale (by linarith) hw he]
  calc
    _ ≤ 2*C*(size W:ℝ)^2 * (2*‖(m:ℂ)-b-x‖) := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) (h.pole hC hm (hy.le.trans hC) hx)
        (norm_nonneg _) (by positivity)
    _ < _ := by nlinarith [show 0 < C*(size W:ℝ)^2*‖(m:ℂ)-b-x‖ by positivity]

end LeanLibrary.BlockWindow
