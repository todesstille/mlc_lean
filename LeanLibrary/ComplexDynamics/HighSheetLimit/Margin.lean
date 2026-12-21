module

public import LeanLibrary.ComplexDynamics.HighSheetLimit.Step

/-! HighSheetLimit — Margin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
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

def margin (ε : ℝ) := 33*(16/ε^2+1)

theorem buffer (hz : z ∈ CriticalUnion.high (H + margin ε)) :
    closedBall (z+1) (16/ε^2+1) ⊆ cone H := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have ha := abs_le.mp ((abs_re_le_norm _).trans hw)
  have hb := abs_le.mp ((abs_im_le_norm _).trans hw)
  simp only [sub_re,add_re,one_re,sub_im,add_im,one_im,add_zero] at ha hb
  have hr : |w.re| ≤ |z.re|+1+(16/ε^2+1) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self z.re,neg_le_abs z.re]
  have hi : |z.im| ≤ |w.im|+(16/ε^2+1) := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self w.im,neg_le_abs w.im]
  change H+33*(16/ε^2+1)+32*(|z.re|+7) < |z.im| at hz
  change H+32*(|w.re|+4) < |w.im|
  linarith

theorem small (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (hz : z ∈ CriticalUnion.high (H + margin ε)) : ‖joint h a G U H z‖ < ε := by
  have hh : z ∈ CriticalUnion.high H := by
    apply lt_of_le_of_lt _ (show H+margin ε+32*(|z.re|+7) < |z.im| from hz)
    exact add_le_add_left (le_add_of_nonneg_right (by unfold margin;positivity)) _
  rw [high_value d c p hh]
  exact small_of_step d.strip.input (d.small (high_cone hh)) he hp
    (step_bound d (by positivity) (buffer hz))

def cap (H A ε : ℝ) := 2*(H+margin ε + 32*(A+7))

theorem bounded (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (h₁ : |z.re| ≤ C + |z.im|/64) (h₂ : ε ≤ ‖joint h a G U H z‖) :
    |z.im| ≤ cap H C ε ∧ |z.re| ≤ C + cap H C ε/64 := by
  have hh : |z.im| ≤ H+margin ε+32*(|z.re|+7) :=
    le_of_not_gt fun h => (small d c p he hp h).not_ge h₂
  unfold cap
  constructor <;> linarith

end LeanLibrary.HighSheetLimit
