module

public import LeanLibrary.ComplexDynamics.EndMultiplier.Angles

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Result

/-! Return maps with their two rotation factors and all marked representatives. -/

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

/-- The angular factor acts on the input of the normalized representative. -/
structure Rotated (s b : ℂ) (Q : Label → ℂ → ℂ) (φ : ℂ → ℂ) : Prop where
  sign : Sign s
  normal : Normalized φ
  marked : ∀ i w, w ∈ cell s i → panel s i w ∈ collar →
    Q i w = turn b * φ (panel s i w)

variable {φ : ℂ → ℂ} {i : Label}

theorem rotated (A : Atlas s Q) (hp : Positive s Q) (he : multiplier s Q = turn b) :
    Rotated s b Q (chart s Q) := by
  refine ⟨A.sign,normalized A hp,?_⟩
  intro i w hw hz
  have hn : multiplier s Q ≠ 0 := (extension A hp).2.2
  rw [← he,ParabolicReturn.chart,filled_eq (panel_ne A.sign hw),A.represent hw hz rfl,mul_div_cancel₀ _ hn]

theorem Rotated.on_panel (L : Rotated s b Q φ) (hw : w ∈ cell s i) (hz : panel s i w ∈ collar) :
    twist (restriction φ) (turn (-b)) (Q i w) = criticalValue * cylinder s w := by
  have hi : turn (-b) * turn b = 1 := by
    unfold turn
    rw [← Complex.exp_add,mul_neg,neg_add_cancel,Complex.exp_zero]
  rw [twist,L.marked i w hw hz,← mul_assoc,hi,one_mul,L.normal.equation hz,
    panel_model L.sign i hw.1,mark_square L.sign]

theorem Rotated.lift_all (L : Rotated s b Q φ) (hx : turn (-b) * x ∈ φ '' collar)
    (hn : x ≠ 0) :
    ∃ i : Label, ∃ w ∈ cell s i, panel s i w ∈ collar ∧ Q i w = x ∧
      twist (restriction φ) (turn (-b)) x = criticalValue * cylinder s w := by
  obtain ⟨z,hz,hx⟩ := hx
  have hi : turn b * turn (-b) = 1 := by
    unfold turn
    rw [← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
  have he : turn b * φ z = x := by rw [hx,← mul_assoc,hi,one_mul]
  have hz' : z ≠ 0 := by
    rintro rfl
    rw [L.normal.map_zero,mul_zero] at he
    exact hn he.symm
  obtain ⟨i,w,hw,rfl⟩ := ModelCollar.covered L.sign hz hz'
  have hf := (L.marked i w hw hz).trans he
  exact ⟨i,w,hw,hz,hf,hf ▸ L.on_panel hw hz⟩

theorem Rotated.jet (L : Rotated s b Q φ) :
    twist (restriction φ) (turn (-b)) 0 = 0 ∧
    HasDerivAt (twist (restriction φ) (turn (-b))) (turn (-b)) 0 := by
  have hd := (L.normal.return_analytic _ ⟨0,collar_zero,L.normal.map_zero⟩).differentiableAt.hasDerivAt
  have hg : HasDerivAt (fun z : ℂ => turn (-b) * z) (turn (-b)) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul (turn (-b))
  rw [L.normal.fixed.2] at hd
  refine ⟨by rw [twist,mul_zero,L.normal.fixed.1],?_⟩
  have hc := (HasDerivAt.comp (h := fun z : ℂ => turn (-b) * z) 0 (by simpa using hd :
    HasDerivAt (restriction φ) 1 (turn (-b) * 0)) hg)
  rw [one_mul] at hc
  exact hc

theorem both {U V : Label → ℂ → ℂ} (ha : 0 < a.re)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (B : Band t r N n)
    (Au : Atlas 1 U) (Lu : Tail h a D W N n t 1 U)
    (Av : Atlas (-1) V) (Lv : Tail h a D W N n t (-1) V) :
    Rotated 1 a⁻¹ U (ParabolicReturn.chart 1 U) ∧
    Rotated (-1) (beta h a)⁻¹ V (ParabolicReturn.chart (-1) V) :=
  ⟨rotated Au (Lu.positive p hn win B Au.sign) (upper Lu Au ha p hn win B),
   rotated Av (Lv.positive p hn win B Av.sign) (lower Lv Av ha p hn win B)⟩

end LeanLibrary.EndMultiplier
