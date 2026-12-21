module

public import LeanLibrary.ComplexDynamics.EndDisplacement.Wide

/-! Use the exact period of the lift to determine the displacement at infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndDisplacement

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.EndSlope
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {d V U : ℕ → ℂ}

theorem slope_ne (p : Passage h a D R ρ W) (e : AtEnd h a d s b) : b ≠ 0 := by
  have ht := (slope e p tendsto_const_nhds (show (1:ℂ) ∈ strip by norm_num [strip])).norm
  have hh : 1-ρ ≤ ‖b*1‖ := by
    apply ge_of_tendsto ht
    filter_upwards with j
    have hu := p.control.start.chart.lower
      (shift_mem e.vertical (show (1:ℂ) ∈ strip by norm_num [strip]) j)
      (shift_mem e.vertical zero_strip j)
    simpa using hu
  intro h;rw [h,zero_mul,norm_zero] at hh
  linarith [p.control.start.slope]

theorem limit_equation (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (e : AtEnd h a d s b) (hu : Tendsto U atTop (𝓝 w)) (hw : w ∈ wide N)
    (hv : Tendsto V atTop (𝓝 z)) (hz : z ∈ wide N)
    (hc : ∀ᶠ j in atTop, Bridge h a D W N n (U j+d j) (V j+d j)) :
    z - w + n = a⁻¹/b := by
  obtain ⟨hl,_⟩ := wide_slope p hn e hu hw
  obtain ⟨hr,ht⟩ := wide_slope p hn e hv hz
  have hf := finite_shift (u' := fun j => extended h a W N (V j + d j)) (n := n) p e ht
    (hc.mono fun _ h => h.flight.stays)
  have he : n*b + b*z - b*w = a⁻¹ := by
    apply tendsto_nhds_unique ((hf.add hr).sub hl)
    apply tendsto_const_nhds.congr'
    filter_upwards [hc] with j hj
    rw [hj.flight.end_eq];ring
  rw [eq_div_iff (slope_ne p e)]
  linear_combination he

theorem height_eventually (p : Passage h a D R ρ W) (e : AtEnd h a d s b)
    (hu : Tendsto U atTop (𝓝 w)) (B : ℝ) :
    ∀ᶠ j in atTop, B ≤ |(U j + d j).im| := by
  have hl : Tendsto (fun j => a.re*(U j).im) atTop (𝓝 (a.re*w.im)) :=
    (continuous_im.continuousAt.tendsto.comp hu).const_mul _
  have hn : 0 < |a.re| := by
    by_contra! h
    have he := p.range.sector.2
    exact p.control.input.nonzero (Complex.ext
      (by rw [zero_re];exact abs_nonpos_iff.mp h)
      (by rw [zero_im];exact abs_nonpos_iff.mp (he.trans h)))
  suffices hh : ∀ᶠ j in atTop, |a.re| * B ≤ |a.re*((U j).im + (d j).im)| by
    filter_upwards [hh] with j hj
    rw [abs_mul] at hj
    rw [add_im]
    exact le_of_mul_le_mul_left hj hn
  rcases e.side with ⟨h,_⟩|⟨h,_⟩
  · filter_upwards [(hl.add_atTop h).eventually (eventually_ge_atTop (|a.re| * B))] with j hj
    rw [mul_add];exact hj.trans (le_abs_self _)
  filter_upwards [(hl.add_atBot h).eventually (eventually_le_atBot (-(|a.re| * B)))] with j hj
  rw [mul_add];exact le_trans (by linarith) (neg_le_abs _)

end LeanLibrary.EndDisplacement
