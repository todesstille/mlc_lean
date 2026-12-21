module

public import LeanLibrary.ComplexDynamics.EndDisplacement.Displacement

/-! Marked displacement limits at the two ends of the high bridge. -/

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

open LeanLibrary.SecondMultiplier
variable {d U : ℕ → ℂ}

theorem eventual (p : Passage h a D R ρ W) (e : AtEnd h a d s b)
    (hu : Tendsto U atTop (𝓝 w)) (hw : w ∈ wide N) (hm : 4*r + w.re + 1 ≤ n) :
    ∀ᶠ j in atTop, eligible D r N n (U j + d j) := by
  have ht : Tendsto (fun j => (U j).re) atTop (𝓝 w.re) :=
    continuous_re.continuousAt.tendsto.comp hu
  filter_upwards [height_eventually p e hu (12*(D+2*(n:ℝ)+2)),
    hu.eventually ((wide_open N).eventually_mem hw),ht (gt_mem_nhds (lt_add_one w.re))]
    with j hh hz h'
  have he : (U j + d j).re = (U j).re := by simp [e.vertical]
  refine ⟨by simpa only [wide,mem_ofPred_eq,he] using hz,?_,hh⟩
  have hi : (index N (U j+d j):ℝ) ≤ (⌊(U j+d j).re⌋₊:ℝ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  rw [he] at hi
  by_cases hn : 0 ≤ (U j).re
  · have hh' : (U j).re < w.re+1 := h'
    linarith [Nat.floor_le hn]
  rw [Nat.floor_eq_zero.mpr (by linarith),Nat.cast_zero] at hi
  linarith [hw.1]

theorem upper_limit (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : Window a D r N n) (hu : Tendsto U atTop (𝓝 w)) (hw : w ∈ wide N)
    (hm : 4*r+w.re+1 ≤ n) (hd : ∀ j, (d j).re = 0)
    (ht : Tendsto (fun j => a.re*(d j).im) atTop atTop) :
    Tendsto (fun j => start h a D W N n (U j+d j) - (U j+d j) + n) atTop (𝓝 a⁻¹) := by
  have e := EndSlope.upper p.control.input hd ht
  simpa only [div_one] using displacement p hn win e hu hw (eventual p e hu hw hm)

theorem lower_limit (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : Window a D r N n) (hu : Tendsto U atTop (𝓝 w)) (hw : w ∈ wide N)
    (hm : 4*r+w.re+1 ≤ n) (hd : ∀ j, (d j).re = 0)
    (ht : Tendsto (fun j => a.re*(d j).im) atTop atBot) :
    Tendsto (fun j => start h a D W N n (U j+d j) - (U j+d j) + n) atTop
      (𝓝 (-(beta h a)⁻¹)) := by
  have e := EndSlope.lower p.control.input hd ht
  have he : a⁻¹ / (-beta h a / a) = -(beta h a)⁻¹ := by
    rw [div_div_eq_mul_div,inv_mul_cancel₀ p.control.input.nonzero,one_div,inv_neg]
  rw [← he]
  exact displacement p hn win e hu hw (eventual p e hu hw hm)

end LeanLibrary.EndDisplacement
