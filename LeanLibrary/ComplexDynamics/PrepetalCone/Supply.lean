module

public import LeanLibrary.ComplexDynamics.PrepetalCone.Ends

/-! PrepetalCone — Supply. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCone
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

/-- The extra threshold is prescribed before choosing the truncation,
the accuracy, the panel length and the parameter radius. -/
structure Deep (ε : ℝ) (d : Profile) (l : ℕ) (μ C δ R H : ℝ)
    (L : (ℂ → ℂ) → ℂ → ℂ) (O T : Operator) : Prop where
  setup : UniformPhysicalBand.Setup ε d l μ C δ R L O T
  enough : ConicalTravel.threshold d ≤ H
  outer : ∃ A : ℝ, Selection A H R ε ∧ 0 ≤ H+32*(A+7) ∧
    UniformChildSlope.Bound T C δ A (1/256)

theorem supply (K H₀ : ℝ) :
    ∃ H ≥ H₀, ∃ R ≥ K, ∃ ε > 0, ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ,
      ∃ δ > 0, ∃ d L O T, Deep ε d l (max R M) C δ R H L O T := by
  obtain ⟨J,D,S,h⟩ := UniformChildSlope.prescribe_fixed
    (by norm_num : (0:ℝ) < 1/256) (by norm_num)
  let A := ChildSlope.intercept (J+1) (1/256)
  let H := max H₀ (max (ConicalTravel.height D S J) (-32*(A+7)))
  have ht : ConicalTravel.height D S J ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : -32*(A+7) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨R,hR,ε,b⟩ := LogarithmicCover.select A H K
  obtain ⟨C,hC,hc⟩ := h ε b.positive b.small
  refine ⟨H,le_max_left _ _,R,hR,ε,b.positive,C,hC,?_⟩
  filter_upwards [hc] with l hl M
  obtain ⟨δ,hδ,d,hj,hρ,hd,hs,hp⟩ := hl (max R M)
  obtain ⟨L,O,T,e⟩ := CalibratedPanel.precise hp
  have hh : ConicalTravel.threshold d ≤ H := by rwa [ConicalTravel.threshold,hd,hs,hj]
  have hv : UniformChildSlope.Bound T C δ A (1/256) := by
    unfold A
    rw [← hj,← hρ]
    exact fun _ _ hb _ ha hf _ hi h' _ _ q _ hz => ChildSlope.signed_tilt e hb ha hf hi h' q hz
  exact ⟨δ,hδ,d,L,O,T,⟨e,le_max_left _ _,A,relax b hh,hv⟩,hh,A,b,by linarith,hv⟩

theorem Deep.outside (e : Deep ε d l μ C δ R H L O T)
    (hb : CriticalInverse.Based h V) (hv : v ∈ ball (0:ℂ) δ)
    (hf : LiftSeam.sector v) (hi : Sign i) (ht : TiltedAngle v)
    (q : Lift s (band (|v⁻¹.re|-C+1)) (surface T h V v i) Z)
    (hz : z ∈ endSet R (|v⁻¹.re|-C)) :
    Z (PrepetalCore.next z) ∈ face s H := by
  obtain ⟨A,b,hH,t⟩ := e.outer
  apply PrepetalCone.outside b q (signed_decay e.setup.precise hb hv hf hi)
    (t _ _ hb _ hv hf _ hi ht _ _ q) hH
  rwa [add_sub_cancel_right]

end LeanLibrary.PrepetalCone
