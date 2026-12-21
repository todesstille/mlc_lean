module

public import LeanLibrary.ComplexDynamics.EndDisplacement.Result

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Result

/-! Perturbed returns on the two infinite half-strips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndMultiplier

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

/-- The location of the translated fundamental interval relative to the inverse chart. -/
structure Band (t : ℂ) (r : ℝ) (N n : ℕ) : Prop where
  left : 0 ≤ t.re+1
  right : t.re+2 ≤ N
  depth : 4*r+t.re+3 ≤ n

/-- Only the unbounded part of the central panel is prescribed here. -/
def Tail (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (W : ℂ → ℂ) (N n : ℕ)
    (t s : ℂ) (Q : Label → ℂ → ℂ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ l ∈ Set.Icc (1:ℝ) 2,
    Q .a (level s H l) = criticalValue * cylinder s (start h a D W N n (level s H l+t)-t)

theorem Band.inside (B : Band t r N n) {H l : ℝ} (hs : Sign s) (hl : l ∈ Set.Icc (1:ℝ) 2) :
    level s H l + t ∈ wide N := by
  have he := (parts hs H l).1
  unfold wide
  simp only [mem_ofPred_eq,add_re,he]
  constructor <;> linarith [hl.1,hl.2,B.left,B.right]

theorem Band.high (B : Band t r N n) (hs : Sign s) (D : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ l ∈ Set.Icc (1:ℝ) 2, eligible D r N n (level s H l+t) := by
  filter_upwards [eventually_ge_atTop (12*(D+2*(n:ℝ)+2)+|t.im|)] with H hH l hl
  obtain ⟨hl',hh⟩ := parts hs H l
  refine ⟨B.inside hs hl,?_,?_⟩
  · have hi : (index N (level s H l+t):ℝ) ≤ (⌊(level s H l+t).re⌋₊:ℝ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    rw [add_re,hl'] at hi
    linarith [B.depth,hl.2,Nat.floor_le (by linarith [hl.1,B.left] : 0 ≤ l+t.re)]
  rw [add_im]
  rcases hs with rfl|rfl
  · simp only [one_re,one_mul] at hh
    linarith [neg_le_abs t.im, le_abs_self ((level 1 H l).im+t.im)]
  · simp only [neg_re,one_re,neg_one_mul] at hh
    linarith [le_abs_self t.im, neg_le_abs ((level (-1) H l).im+t.im)]

theorem log_offset (hs : Sign s) :
    ∃ c : ℂ, ∀ z, cylinder s (z+c) = criticalValue * cylinder s z := by
  have hn : -kappa * -s ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) (by rcases hs with rfl|rfl <;> norm_num)
  refine ⟨Complex.log criticalValue / (-kappa * -s),fun z => ?_⟩
  unfold cylinder CylinderProjection.factor
  rw [mul_add,mul_div_cancel₀ _ hn,Complex.exp_add, Complex.exp_log, mul_comm (Complex.exp _)]
  norm_num [criticalValue]

theorem Tail.positive (L : Tail h a D W N n t s Q)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (B : Band t r N n) (hs : Sign s) : Positive s Q := by
  obtain ⟨c,hc⟩ := log_offset hs
  apply Eventually.frequently
  filter_upwards [L,B.high hs D] with H hH hB
  have ht : ContinuousOn (fun l => start h a D W N n (level s H l+t)) (Set.Icc (1:ℝ) 2) := by
    intro l hl
    exact ((high_analytic p hn win (hB l hl)).1.continuousAt.comp (f := fun l => level s H l+t)
      (show ContinuousAt (fun l => level s H l+t) l by unfold level; fun_prop)).continuousWithinAt
  refine ⟨fun l => start h a D W N n (level s H l+t) - t + c,(ht.sub continuousOn_const).add continuousOn_const,?_,?_⟩
  · have he := high_add p hn win (hB 1 (by norm_num)) (by
      rw [add_right_comm,← ReturnOrder.closed]
      exact B.inside hs (by norm_num))
    simp only [ReturnOrder.closed,add_right_comm (level s H 1) 1 t,he]
    ring
  · intro l hl
    rw [hH l hl,hc]

end LeanLibrary.EndMultiplier
