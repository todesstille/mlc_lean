module

public import LeanLibrary.ComplexDynamics.DeckTransit.Correction

/-! Affine comparison with one translated fundamental strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DeckTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)

def tolerance : ℝ := 4 * (totalBound + periodBound + 2*price + 1)

theorem tolerance_pos : 0 < tolerance := by
  have hh := price_pos
  unfold tolerance totalBound periodBound deviation timeBound;positivity

include p hn in
theorem relative (hz : z ∈ wide N) (hw : w ∈ strip) (ht : |z.im-w.im| * ‖a‖ ≤ 6) :
    ‖time (coefficient h a) a (extended h a W N z) -
      time (coefficient h a) a (W w) - (z-w)‖ ≤ totalBound := by
  have hi := limit_index hn (index_le N z)
  have hc := (p.chain (slice_strip (index_in hz)) hi).1
  have hh := p.control.relative_time hc (by linarith [reserve_pos R D]) hw
    (by simpa using ht)
  simpa only [add_sub_cancel,add_sub_cancel_left,extended] using hh

include p hn in
theorem affine (hz : z ∈ wide N) (hw : w ∈ strip) (ht : |z.im-w.im| * ‖a‖ ≤ 6) :
    ‖extended h a W N z - (W w + (z-w))‖ ≤ tolerance + ‖z-w-a⁻¹‖ / 10^6 := by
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
  have h₃ := correction (coefficient_bound p.control.input)
    (show 1 ≤ ‖v‖ by linarith [hx.dist_zero,precision_large]) hy
    (show 1 ≤ ‖a⁻¹-v‖ by rw [norm_sub_rev];linarith [hx.dist_next,precision_large]) hy'
  have he : ‖v-y-(z-w-a⁻¹)‖ ≤ totalBound + periodBound +
      (2*‖v-y‖ / 10^8 + 2*price) := by
    rw [show v-y-(z-w-a⁻¹) = (T v-T (W w)-(z-w)) - (T y-T (W w)-a⁻¹) -
        (T v-T y-(v-y)) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [show extended h a W N z - (W w + (z-w)) = v-y-(z-w-a⁻¹) by unfold v y;ring]
  unfold tolerance
  linarith [norm_le_norm_sub_add (v-y) (z-w-a⁻¹),norm_nonneg (z-w-a⁻¹),norm_nonneg (v-y-(z-w-a⁻¹))]

end LeanLibrary.DeckTransit
