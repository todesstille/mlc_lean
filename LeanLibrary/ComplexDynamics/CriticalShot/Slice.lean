module

public import LeanLibrary.ComplexDynamics.MovingPhase.Result

/-! The critical orbit as a function of the signed parabolic transit phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalShot

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.MovingPhase
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

/-- Parameter on a fixed time slice. -/
def angle (m : ℕ) (t : ℂ) := ((m:ℂ)-t)⁻¹

theorem admissible (hd : 0 < r) (hm : r⁻¹ < (m:ℝ)) (ht : t.re ≤ 0)
    (hi : |t.im| ≤ (m:ℝ)-t.re) :
    angle m t ∈ ball (0:ℂ) r ∧ angle m t ≠ 0 ∧ |(angle m t).im| ≤ (angle m t).re := by
  have hx : r⁻¹ < ((m:ℂ)-t).re := by rw [sub_re,natCast_re];linarith
  have hy := hx.trans_le (re_le_norm _)
  have hz : (m:ℂ)-t ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hd).trans hy)
  refine ⟨?_,inv_ne_zero hz,?_⟩
  · rw [angle,mem_ball,dist_zero_right,norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hz) hd).mpr hy
  · rw [angle,inv_im,inv_re,abs_div,abs_neg,abs_of_nonneg (normSq_nonneg _),
      sub_im,natCast_im,zero_sub,abs_neg,sub_re,natCast_re]
    exact div_le_div_of_nonneg_right hi (normSq_nonneg _)

theorem mark_bound (hb : ‖w‖ ≤ 2*(J:ℝ)+1) (hc : ‖x‖ = 1/2)
    (ha : ‖a‖ < 1 / (2*(J:ℝ)+2)) :
    |(w+(n:ℂ)).im-x.im| * ‖a‖ ≤ 6 := by
  rw [add_im,natCast_im,add_zero]
  have hl : |w.im-x.im| ≤ 2*(J:ℝ)+2 := by
    linarith [abs_im_le_norm w,abs_im_le_norm x,abs_sub w.im x.im]
  apply le_trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  linarith [(lt_div_iff₀ (by positivity)).mp ha]

theorem shot_bound (hn : J+n = m) (ht : a⁻¹ = (m:ℂ)-t)
    (hc : ‖x‖ = 1/2) (hb : ‖w‖ ≤ 2*(J:ℝ)+1)
    (he : ‖y - ((R:ℂ)+x+(w+(n:ℂ)-x))‖ ≤
      tolerance + ‖w+(n:ℂ)-x-a⁻¹‖ / 10^6) :
    ‖y-a⁻¹-t‖ ≤ (tolerance+|R|+4*(J:ℝ)+4) + ‖t‖ / 10^6 := by
  subst m
  rw [ht,Nat.cast_add] at he ⊢
  rw [show w+(n:ℂ)-x-(J+n-t) = (w-(J:ℂ)-x)+t by ring] at he
  have hj : ‖(J:ℂ)‖ = J := by simp
  have hr : ‖(R:ℂ)‖ = |R| := by simp
  rw [show y-((J:ℂ)+n-t)-t =
    (y - ((R:ℂ)+x+(w+(n:ℂ)-x))) + ((R:ℂ)+(w-J)) by ring]
  apply le_trans (norm_add_le _ _)
  linarith [norm_sub_le w (J:ℂ),norm_sub_le (w-J) x,norm_add_le (w-J-x) t,
    norm_add_le (R:ℂ) (w-J),Nat.cast_nonneg (α := ℝ) J]

end LeanLibrary.CriticalShot
