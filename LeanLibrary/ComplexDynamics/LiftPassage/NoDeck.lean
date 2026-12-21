module

public import LeanLibrary.ComplexDynamics.LiftPassage.Period

/-! No nonzero deck translation is possible before a bounded terminal interval. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.SeamTime

theorem period_clear (m : Control h a R ρ W) (hw : w ∈ strip) :
    ‖a⁻¹‖ ≤ 8*‖a⁻¹-W w‖ ∧ ‖a⁻¹‖ ≤ 8*‖W w+a⁻¹‖ := by
  have ht := m.start.positive
  have hg := m.start.gap
  have hp := m.start.angle.inverse
  rw [abs_of_nonneg (by linarith : 0 ≤ a⁻¹.re)] at hp
  have hu := norm_le_abs_re_add_abs_im a⁻¹
  rw [abs_of_nonneg (by linarith : 0 ≤ a⁻¹.re)] at hu
  have he {p : ℂ} (h₁ : a⁻¹.re ≤ 2 * |R-p.re|) (h₂ : |p.im| ≤ a⁻¹.re) :
      ‖a⁻¹‖ ≤ 8*‖W w-p‖ := by
    have hh := separation (by linarith : 16 ≤ |R-p.re|) (by linarith : |p.im| ≤ 2 * |R-p.re|)
      hw (m.start.chart.displacement w hw) m.start.slope
    linarith [hh.1]
  rw [norm_sub_rev a⁻¹ (W w),← sub_neg_eq_add]
  exact ⟨he (by linarith [neg_le_abs (R-a⁻¹.re)]) hp,he
    (by rw [neg_re]; linarith [le_abs_self (R- -a⁻¹.re)]) (by rwa [neg_im,abs_neg])⟩

def periodBound : ℝ := 10^12*(18+4*Real.pi)

theorem time_period (m : Control h a R ρ W) (hw : w ∈ strip) :
    ‖time (coefficient h a) a (W w+a⁻¹) - time (coefficient h a) a (W w) - a⁻¹‖ ≤
      periodBound := by
  let v := W w
  have hp : 0 < ‖a⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero m.input.nonzero)
  obtain ⟨hl,hr⟩ := period_clear m hw
  change ‖a⁻¹‖ ≤ 8*‖a⁻¹-v‖ at hl
  change ‖a⁻¹‖ ≤ 8*‖v+a⁻¹‖ at hr
  have hd : 0 < ‖v‖ := by
    have hv : precision ≤ ‖v‖ := (m.start.safe hw).1.dist_zero
    linarith [precision_large]
  have hb : ‖v+a⁻¹‖ ≤ 17*‖a⁻¹-v‖ := by
    linarith [norm_add_le v a⁻¹,norm_sub_norm_le v a⁻¹,norm_sub_rev v a⁻¹]
  have hc : ‖a⁻¹-v‖ ≤ 17*‖v+a⁻¹‖ := by
    have he := norm_sub_norm_le v (-a⁻¹)
    rw [norm_neg,sub_neg_eq_add] at he
    linarith [norm_sub_le a⁻¹ v]
  have hx := log_ratio (by linarith : 0 < ‖v+a⁻¹‖) (by linarith : 0 < ‖a⁻¹-v‖) hb hc
  have hy := log_ratio (z := -v) (w := v) (L := 1) (by rwa [norm_neg]) hd
    (by rw [norm_neg,one_mul]) (by rw [norm_neg,one_mul])
  let b := coefficient h a
  have he : time b a (v+a⁻¹) - time b a v - a⁻¹ =
      -b * ((Complex.log (v+a⁻¹)-Complex.log (a⁻¹-v)) + (Complex.log (-v)-Complex.log v)) := by
    unfold time
    rw [show a⁻¹-(v+a⁻¹) = -v by ring]
    ring
  refine (congrArg norm he).le.trans ?_
  rw [norm_mul,norm_neg]
  exact mul_le_mul (coefficient_bound m.input) ((norm_add_le _ _).trans (by linarith))
    (norm_nonneg _) (by norm_num)

def loss : ℝ := totalBound + periodBound + 5

theorem loss_pos : 0 < loss := by
  unfold loss totalBound periodBound deviation timeBound
  positivity

theorem no_deck (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ)+loss ≤ a⁻¹.re) (hw : w ∈ strip) (he : u n = W w + k/a) : k = 0 := by
  by_contra hk
  have hn' : (n:ℝ) ≤ a⁻¹.re := by linarith [loss_pos]
  have hd := height_difference m c hn' hw he hk
  have hp := period_test m c hn' hw he hk
  subst k
  rw [Int.cast_one,one_div] at he hd
  have ht : |z.im-w.im| * ‖a‖ ≤ 6 := by
    have hu := abs_im_le_norm (z-w)
    rw [sub_im] at hu
    have ha := mul_le_mul_of_nonneg_right
      (hu.trans (hd.trans (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by norm_num))))
      (norm_nonneg a)
    rw [norm_inv,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr m.input.nonzero)] at ha
    linarith
  have hr := m.relative_time c hn' hw ht
  rw [he] at hr
  have hb := time_period m hw
  have hu := (abs_le.mp ((abs_re_le_norm _).trans hr)).2
  have hv := (abs_le.mp ((abs_re_le_norm _).trans hb)).1
  simp only [sub_re,add_re,natCast_re] at hu hv
  unfold loss at hn
  linarith [(abs_le.mp (re_strip c.mem)).2,(abs_le.mp (re_strip hw)).1]

end LeanLibrary.LiftPassage
