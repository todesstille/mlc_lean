module

public import LeanLibrary.ComplexDynamics.PassageChord.Result

/-! Two-point bound on the actual lifted child band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildChord
open LeanLibrary.PassageChord LeanLibrary.ChildSlope
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

def loss (n : ℕ) (ρ : ℝ) : ℝ :=
  (6000*n + 10*Real.pi + 4*ρ*(2+6000*n))/(2*Real.pi)

theorem read_chord (hs : Sign s) (hp : 0 ≤ ρ) (hg : ‖x‖ ≤ 6000*n)
    (he : ChildLift.factor s * v + x + y = 0)
    (hw : |y.im| ≤ 10*Real.pi + 4*ρ*(2+|y.re|)) :
    |v.re| ≤ loss n ρ + 4*ρ*|v.im| := by
  have ha := congrArg Complex.re he
  have hb := congrArg Complex.im he
  simp only [add_re,add_im,zero_re,zero_im] at ha hb
  have hy : |y.re| ≤ 2*Real.pi*|v.im| + 6000*n := by
    rw [show y.re = -((ChildLift.factor s*v).re+x.re) by linarith,abs_neg]
    apply (abs_add_le ..).trans
    rw [(signs hs v).2]
    exact add_le_add le_rfl ((abs_re_le_norm _).trans hg)
  have hc : 2*Real.pi*|v.re| ≤ 6000*n + |y.im| := by
    rw [← (signs hs v).1,show (ChildLift.factor s*v).im = -(x.im+y.im) by linarith,abs_neg]
    exact (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans hg) le_rfl)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*Real.pi by positivity)
  rw [loss,mul_add,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left hy hp]

theorem bound (q : Lift s (band B) U Y) (h1 : (1:ℂ) ∈ band B)
    (hp : 0 ≤ ρ) (hg : ContinuousOn G (band B)) (hw : ContinuousOn W (band B))
    (he : ∀ w ∈ band B, U w * Complex.exp (G w) * Complex.exp (W w) = x)
    (hc : ∀ w ∈ band B, ‖G w‖ ≤ 3000*n)
    (hz : z ∈ band B) (hb : w ∈ band B)
    (hd : |(W z-W w).im| ≤ 10*Real.pi+4*ρ*(2+|(W z-W w).re|)) :
    |(Y z-Y w).re| ≤ loss n ρ + 4*ρ*|(Y z-Y w).im| := by
  refine read_chord (x := G z-G w) q.sign hp ?_ ?_ hd
  · linarith [norm_sub_le (G z) (G w),hc z hz,hc w hb]
  rw [mul_sub]
  linear_combination ChildSlope.anchored q h1 hg hw he hz - ChildSlope.anchored q h1 hg hw he hb

end LeanLibrary.ChildChord
