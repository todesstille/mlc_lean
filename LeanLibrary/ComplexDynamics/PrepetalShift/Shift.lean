module

public import LeanLibrary.ComplexDynamics.ForwardReading.Result

/-! Which inverse translations preserve the pre-petal identity? -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalShift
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

/-- Suppose the desired time is n+1 and the proposed shift is m+1.
At the last step this pullback necessarily picks the ordinary petal. -/
theorem forced (ht : f^[n+1] x = y) (hs : f^[m+1] x = z) :
    f^[n] z = f^[m] y := by
  rw [← hs,← ht,← iterate_add_apply,← iterate_add_apply]
  rw [show n+(m+1) = m+(n+1) by omega]

/-- A second preimage at the translated argument rules out every
inverse branch of the proposed length, including at a single point. -/
theorem impossible (hp : f^[n] z ≠ f^[m] y) :
    ¬ ∃ x, f^[n+1] x = y ∧ f^[m+1] x = z :=
  fun ⟨_,ht,hs⟩ => hp (forced ht hs)

/-- If one changes the label along the dynamics instead, the translated
domain of a pre-petal changes with it. For fixed truncation R the same
test applies before and after the shift. -/
def allowed (D : Set ℂ) (R : ℝ) (j : ℤ) (w : ℂ) := w - (R - (j:ℂ)) ∈ D

theorem label (D : Set ℂ) (R : ℝ) (j m : ℤ) (w : ℂ) :
    allowed D R (j-m) (w+m) ↔ allowed D R j w := by
  unfold allowed
  rw [Int.cast_sub,show w+(m:ℂ)-(R-((j:ℂ)-m)) = w-(R-(j:ℂ)) by ring]

def other (a z : ℂ) := (-16/27 - turn a * z) / turn a

theorem alternate (a z : ℂ) :
    twist Qzero (turn a) (other a z) = twist Qzero (turn a) z := by
  have hn : turn a ≠ 0 := Complex.exp_ne_zero _
  rw [twist,other,mul_div_cancel₀ _ hn,twist,Qzero,Qzero]
  ring

theorem distinct (hv : ‖turn a * z‖ ≤ 1/5) : other a z ≠ z := by
  intro he
  have hn : turn a ≠ 0 := Complex.exp_ne_zero _
  rw [other,div_eq_iff hn] at he
  have h : turn a * z = (-8:ℂ)/27 := by linear_combination -(1/2)*he
  rw [h] at hv
  norm_num [norm_div] at hv

theorem onto (a : ℂ) : Surjective (twist Qzero (turn a)) := by
  intro z
  have hn : turn a ≠ 0 := Complex.exp_ne_zero _
  refine ⟨CriticalInverse.quadratic z / turn a,?_⟩
  rw [twist,mul_div_cancel₀ _ hn,CriticalInverse.quadratic_right]

end LeanLibrary.PrepetalShift
