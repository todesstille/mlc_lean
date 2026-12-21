module

public import LeanLibrary.ComplexDynamics.HighSheetLimit.Margin

/-! HighSheetLimit — Result. -/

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

def retreat (H C ε : ℝ) := C+cap H C ε/64 + 4

/-- On every fixed annulus the new inverse equals the ordinary horn reading
after the same finite number of steps. -/
theorem ordinary (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hs : Sign s) (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (hm : retreat H C ε ≤ m) (hb : m+retreat H C ε ≤ B)
    (hz : z ∈ CriticalUnion.high H) (h₁ : |z.re| ≤ C + |z.im|/64)
    (h₂ : ε ≤ ‖joint h a G U H z‖) :
    ForwardReading.Access h V a s U B m (joint h a G U H z) (liftPoint s z) z := by
  have ha := abs_le.mp (bounded d c p he hp h₁ h₂).2
  unfold retreat at hm hb
  have hl : 3 ≤ (z+1+m).re := by rw [add_re,add_re,one_re,natCast_re];linarith
  have hu : (z+1+m).re < B := by rw [add_re,add_re,one_re,natCast_re];linarith
  have ht := ForwardReading.forward d c p (.inr hz) hl hu.le
  have hr := ForwardReading.read d c p (.inr hz) hl hu.le
  have hs' : 1 < (z+1+m).re := by linarith
  refine ⟨ht,⟨hs',hu⟩,ForwardReading.regular_rho c.toNormalized p.based hs' hu ht,hr,?_⟩
  rw [hr]
  simpa only [Int.cast_one] using PhysicalBand.translated hs z 1

variable {A₀ : ℝ}

theorem coincide (d : Rigid h a U B H J) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hs : Sign s) (ha : Narrow A A₀) (h0 : 0 ∈ A)
    (hc : 0 ≤ A₀) (hw : widthNeeded J (A₀+3) ≤ B)
    (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (hm : retreat H (A₀+3) ε ≤ m) (hb : m+retreat H (A₀+3) ε ≤ B) :
    let S := ConicalTube.tube s H A₀ A
    let g := joint h a G U H
    ∀ x ∈ g '' S, ε ≤ ‖x‖ →
      AnalyticAt ℂ (ForwardReading.rho h a U B m) x ∧
        readOn s g S x = liftPoint s (ForwardReading.rho h a U B m x) := by
  rintro S g _ ⟨z,hz,rfl⟩ hx
  have hl := ha.enlarge z hz.2 0 (self_subset_thickening (show (0:ℝ) < 1 by norm_num) _ h0)
  rw [zero_im,zero_re,sub_zero,sub_zero] at hl
  have h' : z ∈ CriticalUnion.high H :=
    lt_of_le_of_lt (add_le_add_left (show H ≤ ceilingHeight H (A₀+3) by
      unfold ceilingHeight;linarith [d.high]) _) (face_high hs hz.1)
  have he' := ordinary d.room c p hs he hp hm hb h' hl hx
  have hi := (d.chart c p hc hw hs ha).injective.leftInvOn_invFunOn hz
  exact ⟨he'.analytic,(congrArg (liftPoint s) hi).trans he'.projects.symm⟩

end LeanLibrary.HighSheetLimit
