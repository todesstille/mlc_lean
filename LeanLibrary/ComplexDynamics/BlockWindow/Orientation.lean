module

public import LeanLibrary.ComplexDynamics.BlockWindow.Scale

/-! BlockWindow — Orientation. -/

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

theorem Frame.imag (h : Frame L m b) (hx : 1 < ‖(m:ℂ)-x‖) :
    (window L m x).im = x.im / normSq ((m:ℂ)-b-x) / (size L:ℝ)^2 := by
  rw [h.value x hx,← ofReal_natCast,← ofReal_pow,add_im,div_ofReal_im,inv_im]
  simp [offset,h.real]

theorem Frame.below (h : Frame L m b) (hx : 1 < ‖(m:ℂ)-x‖) :
    (window L m x).im < 0 ↔ x.im < 0 := by
  rw [h.imag hx,div_lt_iff₀ (pow_pos (size_pos L) _),zero_mul,
    div_lt_iff₀ (normSq_pos.mpr (h.nonzero hx)),zero_mul]

theorem Frame.increasing (h : Frame L m b)
    (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) (hx' : x.im = 0) (hy' : y.im = 0)
    (he : x.re < y.re) : (window L m x).re < (window L m y).re := by
  have hd := congrArg Complex.re (h.subtract (far hC hm hx) (far hC hm hy))
  rw [← ofReal_natCast,← ofReal_pow] at hd
  simp only [mul_re,sub_re,sub_im,mul_im,hx',hy',h.real,intCast_re,intCast_im,
    ofReal_re,ofReal_im,sub_zero,mul_zero,zero_mul,add_zero] at hd
  have hb := abs_le.mp ((abs_re_le_norm b).trans h.small)
  have ha := abs_le.mp ((abs_re_le_norm x).trans hx)
  have hd' := abs_le.mp ((abs_re_le_norm y).trans hy)
  have hp : 0 < (m-b.re-x.re)*(m-b.re-y.re) := by
    rcases le_abs.mp hm with hm|hm
    · exact mul_pos (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  by_contra! hne
  linarith [mul_nonneg (sub_nonneg.mpr hne) (mul_pos hp (pow_pos (size_pos L) 2)).le]

theorem Frame.transport (h : Frame L m b) (hC : 1 ≤ C) (hm : 4*C+4 ≤ |(m:ℝ)|)
    (hw : Valid W) (ht : Barrier S (offset W) u v) (hs : ∀ z ∈ S, ‖z‖ ≤ C) :
    Barrier (window L m '' S) (offset (L ++ m::W)) (window L m u) (window L m v) := by
  have hr : ContinuousOn (window L m) S :=
    fun z hz => (h.diff (far hC hm (hs z hz))).continuousAt.continuousWithinAt
  have hy : ‖offset W‖ ≤ C := (mem_ball_zero_iff.mp (center_inside hw)).le.trans hC
  have hi : (offset W).im = 0 := by simp [offset]
  have hi' : (offset (L ++ m::W)).im = 0 := by simp [offset]
  have hu := ht.left_im.trans hi
  have hv := ht.right_im.trans hi
  refine ⟨ht.compact.image_of_continuousOn hr,ht.connected.image _ hr,
    mem_image_of_mem _ ht.left,mem_image_of_mem _ ht.right,?_,?_,?_,?_,?_,?_⟩
  · rw [h.imag (far hC hm (hs _ ht.left)),hu,hi'];simp
  · rw [h.imag (far hC hm (hs _ ht.right)),hv,hi'];simp
  · rw [← at_tail]
    exact h.increasing hC hm (hs _ ht.left) hy hu hi ht.left_re
  · rw [← at_tail]
    exact h.increasing hC hm hy (hs _ ht.right) hi hv ht.right_re
  · rintro _ ⟨z,hz,rfl⟩
    rw [hi',h.imag (far hC hm (hs _ hz))]
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg ((ht.below _ hz).trans_eq hi) (normSq_nonneg _)) (sq_nonneg _)
  rintro ⟨z,hz,he⟩
  have hd := h.subtract (far hC hm (hs z hz)) (far hC hm hy)
  rw [at_tail,he,sub_self,zero_mul] at hd
  exact ht.avoids ((sub_eq_zero.mp hd.symm) ▸ hz)

end LeanLibrary.BlockWindow
