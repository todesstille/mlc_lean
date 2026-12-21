module

public import LeanLibrary.ComplexDynamics.PanelDisplacement.Patches

/-! PanelDisplacement — Delay. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelDisplacement

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}

/-- The extra displacement includes the common flight length, in parent turns. -/
def delay (s b : ℂ) (l : ℕ) (E : Label → ℂ → ℂ) (φ : ℂ → ℂ) (x : ℂ) :=
  descend s (changes l E) (invFunOn φ collar (turn (-b) * x))

def active (b : ℂ) (φ : ℂ → ℂ) := {x | turn (-b) * x ∈ φ '' collar ∧ x ≠ 0}

theorem chart_inverse (d : ParabolicReturn.Normalized φ) (hy : y ∈ φ '' collar) :
    AnalyticAt ℂ (invFunOn φ collar) y := by
  have hc : HolomorphicCollar.Normalizers (fun _ => φ) univ :=
    ⟨isOpen_univ,fun _ _ => d,fun _ hx => (d.analytic _ hx.2).comp analyticAt_snd⟩
  exact (hc.inverse (mem_univ 0) hy).comp (f := fun z => ((0:ℂ),z))
    (analyticAt_const.prod analyticAt_id)

theorem panel_inv (d : Rotated s b (projection s E) φ) (hw : w ∈ cell s i)
    (hc : panel s i w ∈ collar) :
    invFunOn φ collar (turn (-b) * projection s E i w) = panel s i w := by
  have hi : turn (-b) * turn b = 1 := by
    unfold turn
    rw [← Complex.exp_add,mul_neg,neg_add_cancel,Complex.exp_zero]
  rw [d.marked i w hw hc,← mul_assoc,hi,one_mul,d.normal.injective.leftInvOn_invFunOn hc]

theorem delay_eq (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (hw : w ∈ cell s i) (hc : panel s i w ∈ collar) :
    delay s b l E φ (projection s E i w) = E i w - w + l := by
  rw [delay,panel_inv d hw hc]
  exact represent p hw hc rfl

theorem delay_cont (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (hx : x ∈ active b φ) : ContinuousAt (delay s b l E φ) x := by
  have ho : ContinuousAt (fun z => invFunOn φ collar (turn (-b)*z)) x :=
    (chart_inverse d.normal hx.1).continuousAt.comp (continuousAt_const.mul continuousAt_id)
  obtain ⟨i,w,hw,hc,he,_⟩ := d.lift_all hx.1 hx.2
  refine ContinuousAt.comp (g := descend s (changes l E)) (continuous p ?_) ho
  rw [← he,panel_inv d hw hc]
  exact ⟨hc,panel_ne p.sign hw⟩

end LeanLibrary.PanelDisplacement
