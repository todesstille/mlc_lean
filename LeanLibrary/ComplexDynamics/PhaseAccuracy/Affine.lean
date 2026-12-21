module

public import LeanLibrary.ComplexDynamics.PhaseAccuracy.Logs

/-! PhaseAccuracy — Affine. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseAccuracy

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.AnalyticMotion

variable {J m : ℕ} {T : ℝ}

def overhead (ε : ℝ) :=
  totalBound + periodBound + 2*allowance (ε/4) + ε/2*tolerance

theorem affine_error (hp : 0 < ε)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (hw : w ∈ strip) (ht : |z.im-w.im| * ‖a‖ ≤ 6) :
    ‖extended h a W N z - (W w + (z-w))‖ ≤ overhead ε + ε * ‖z-w-a⁻¹‖ := by
  have hc₀ := DeckTransit.affine p hn hz hw ht
  have hi := limit_index hn (index_le N z)
  have hc := (p.chain (slice_strip (index_in hz)) hi).2.1
  let v := extended h a W N z
  let y := W w+a⁻¹
  have hx : Safe a v := hc
  have hm := (p.control.start.safe hw).1.dist_zero
  have hy : 1 ≤ ‖y‖ := by
    have hh := (period_clear p.control hw).2
    unfold y;linarith [p.range.real,Complex.re_le_norm a⁻¹]
  have hy' : 1 ≤ ‖a⁻¹-y‖ := by
    rw [show a⁻¹-y = -W w by unfold y;ring,norm_neg]
    linarith [precision_large]
  let T := time (coefficient h a) a
  have h₁ : ‖T v - T (W w) - (z-w)‖ ≤ totalBound := relative p hn hz hw ht
  have h₂ : ‖T y - T (W w) - a⁻¹‖ ≤ periodBound := time_period p.control hw
  have h₃ := repair (show 0 < ε/4 by positivity) (coefficient_bound p.control.input)
    (show 1 ≤ ‖v‖ by linarith [hx.dist_zero,precision_large]) hy
    (show 1 ≤ ‖a⁻¹-v‖ by rw [norm_sub_rev];linarith [hx.dist_next,precision_large]) hy'
  have he : ‖v-y-(z-w-a⁻¹)‖ ≤ totalBound + periodBound +
      (2*(ε/4)*‖v-y‖ + 2*allowance (ε/4)) := by
    rw [show v-y-(z-w-a⁻¹) = (T v-T (W w)-(z-w)) - (T y-T (W w)-a⁻¹) -
        (T v-T y-(v-y)) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [show extended h a W N z - (W w + (z-w)) = v-y-(z-w-a⁻¹) by unfold v y;ring]
  rw [show extended h a W N z - (W w + (z-w)) = v-y-(z-w-a⁻¹) by unfold v y;ring] at hc₀
  have h₄ : ‖v-y‖ ≤ tolerance + 2*‖z-w-a⁻¹‖ := by
    linarith [norm_le_norm_sub_add (v-y) (z-w-a⁻¹),norm_nonneg (z-w-a⁻¹)]
  unfold overhead
  linarith [mul_le_mul_of_nonneg_left h₄ hp.le]

end LeanLibrary.PhaseAccuracy
