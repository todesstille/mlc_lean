module

public import LeanLibrary.ComplexDynamics.EndMultiplier.Tail

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Result

/-! Recover the derivative from a single sequence on the central panel. -/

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

theorem edge_limit (A : Atlas s Q) (hp : Positive s Q) :
    Tendsto (fun j : ℕ => Q .a (level s j 1) /
      (criticalValue * cylinder s (level s j 1))) atTop (𝓝 (multiplier s Q)) := by
  obtain ⟨G,hG,_,he⟩ := simple A hp
  have eq : filled s Q =ᶠ[𝓝 0] fun z => model z * G z := by
    apply eventually_nhdsWithin_iff.mp at he
    filter_upwards [he] with z hz
    by_cases hz' : z = 0
    · simp [hz',filled_zero,model]
    rw [filled_eq hz',hz hz']
  have hd : multiplier s Q = G 0 := by
    rw [multiplier,eq.deriv_eq]
    have hm := (model_deriv 0).1.differentiableAt.hasDerivAt.mul hG.differentiableAt.hasDerivAt
    change deriv (model * G) 0 = _
    rw [hm.deriv,(model_deriv 0).2]
    simp [model]
  rw [hd]
  apply tendsto_def.mpr
  intro V hV
  have he' : ∀ᶠ z in 𝓝[≠] (0:ℂ), descend s Q z = model z * G z ∧ z ∈ collar ∧ G z ∈ V :=
    he.and (eventually_nhdsWithin_of_eventually_nhds
      ((collar_open.eventually_mem collar_zero).and (hG.continuousAt hV)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (circles_near A.sign he')] with j hj
  obtain ⟨h1,h2,h3⟩ := hj 1 (by norm_num)
  have hw := level_cell A.sign (Nat.cast_nonneg (α := ℝ) j) (by norm_num : (1:ℝ) ∈ Set.Icc 1 2)
  unfold circlePoint at *
  rw [A.represent hw h2 rfl,panel_model A.sign .a hw.1,mark_square A.sign] at h1
  have hx : criticalValue * cylinder s (level s j 1) ≠ 0 :=
    mul_ne_zero (by norm_num [criticalValue]) (Complex.exp_ne_zero _)
  change Q .a _ / _ ∈ V
  rwa [h1,mul_div_cancel_left₀ _ hx]

theorem projected_ratio (hs : Sign s) (w z t : ℂ) (n : ℕ) :
    criticalValue * cylinder s (z-t) / (criticalValue * cylinder s w) =
    cylinder s (z-(w+t)+n) := by
  rw [mul_div_mul_left _ _ (by norm_num [criticalValue] : criticalValue ≠ 0)]
  have he : cylinder s (z-(w+t)+n) = cylinder s (z-t-w) :=
    (cylinder_eq hs).mpr (Or.inr ⟨n,by ring⟩)
  rw [he]
  unfold cylinder CylinderProjection.factor
  rw [mul_sub _ (z-t) w,Complex.exp_sub]

theorem Tail.derivative (L : Tail h a D W N n t s Q)
    (A : Atlas s Q) (hp : Positive s Q)
    (hl : Tendsto (fun j : ℕ => start h a D W N n (level s j 1+t)-(level s j 1+t)+n)
      atTop (𝓝 b)) : multiplier s Q = turn (s*b) := by
  have hc : Continuous (cylinder s) := by unfold cylinder CylinderProjection.factor;fun_prop
  have ht := (hc.tendsto b).comp hl
  have he : turn (s*b) = cylinder s b := by
    unfold turn cylinder CylinderProjection.factor
    congr 1
    ring
  rw [he]
  refine tendsto_nhds_unique (edge_limit A hp) (ht.congr' ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually L] with j hj
  rw [hj 1 (by norm_num),projected_ratio A.sign _ _ _ n]
  rfl

end LeanLibrary.EndMultiplier
