module

public import LeanLibrary.ComplexDynamics.ChildSlope.Anchor

/-! ChildSlope — Bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildSlope
open LeanLibrary.PassageLog
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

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
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

def intercept (n : ℕ) (ρ : ℝ) :=
  (6000*n + 2*(8*Real.pi + 4*ρ*(2+markCost+3000*n)))/(2*Real.pi)

theorem bound (q : Lift s (band B) U Y) (h1 : (1:ℂ) ∈ band B)
    (hp : 0 ≤ ρ) (hg : ContinuousOn G (band B)) (hw : ContinuousOn W (band B))
    (he : ∀ w ∈ band B, U w * Complex.exp (G w) * Complex.exp (W w) = x)
    (hc : ∀ w ∈ band B, ‖G w‖ ≤ 3000*n)
    (hd : ∀ w ∈ band B, |(W w).im| ≤
      8*Real.pi + 4*ρ*(2+|Real.log ‖U w * Complex.exp (G w)‖|))
    (hz : z ∈ band B) :
    |(Y z).re| ≤ intercept n ρ + 4*ρ*|(Y z).im| := by
  let K := 8*Real.pi + 4*ρ*(2+markCost+3000*n)
  have hu (w : ℂ) (h : w ∈ band B) :
      |(W w).im| ≤ K + 4*ρ*(2*Real.pi*|(Y w).im|) := by
    have ht := norm_read (x := G w) q rfl h
    apply (hd w h).trans
    unfold K
    linarith [mul_le_mul_of_nonneg_left (ht.trans (add_le_add_right (hc w h) _)) hp]
  have hx := hu 1 h1
  rw [q.mark,zero_im,abs_zero,mul_zero,mul_zero,add_zero] at hx
  have hh := congrArg Complex.im (anchored q h1 hg hw he hz)
  simp only [add_im] at hh
  have ht := abs_le.mp ((abs_im_le_norm _).trans (hc z hz))
  have hs := abs_le.mp ((abs_im_le_norm _).trans (hc 1 h1))
  have hb : |(ChildLift.factor s * Y z).im| ≤
      6000*n + 2*K + 4*ρ*(2*Real.pi*|(Y z).im|) := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_le.mp (hu z hz)).1,(abs_le.mp (hu z hz)).2]
  rw [(signs q.sign _).1] at hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*Real.pi by positivity)
  rw [intercept,mul_add,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  unfold K at hb
  linarith

end LeanLibrary.ChildSlope
