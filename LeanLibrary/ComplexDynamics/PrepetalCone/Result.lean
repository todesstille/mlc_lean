module

public import LeanLibrary.ComplexDynamics.PrepetalCone.Supply

/-! PrepetalCone — Result. -/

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

/-- Use a genuine analytic representative on both closed edges. -/
def entry (s : ℂ) (P : ℝ) (Y Z : ℂ → ℂ) :=
  BandContinuation.beyond s P Y Z ∘ PrepetalCore.next

structure Enter (s : ℂ) (P R H : ℝ) (Y Z : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (entry s P Y Z) (band (P-1))
  agrees : EqOn (entry s P Y Z) (Z ∘ PrepetalCore.next) (band (P-1))
  reads : EqOn (liftPoint s ∘ entry s P Y Z) (Y ∘ PrepetalCore.next) (band (P-1))
  outer : MapsTo (entry s P Y Z) (endSet R (P-1)) (face s H)

theorem step (hz : z ∈ band (P-1)) : PrepetalCore.next z ∈ band P := by
  refine ⟨shift_target hz.1,?_⟩
  rw [PrepetalCore.next,add_re,one_re];linarith [hz.2]

theorem Deep.enter (e : Deep ε d l μ C δ R H L O T)
    (hb : CriticalInverse.Based h V) (hv : v ∈ ball (0:ℂ) δ)
    (hf : LiftSeam.sector v) (hi : Sign i) (ht : TiltedAngle v)
    (q : Lift s (band (|v⁻¹.re|-C+1)) (surface T h V v i) Z) :
    Enter s (|v⁻¹.re|-C+1) R H (surface T h V v i) Z := by
  have ha : AnalyticOnNhd ℂ (surface T h V v i) (band (|v⁻¹.re|-C+1)) := by
    unfold surface
    split_ifs with hp
    · have hp' : 0 ≤ v⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
      rw [abs_of_nonneg hp']
      exact (e.setup.precise.base hb hv hf.1 (by simpa [abs_of_pos hp] using hf.2) hi).2.2.analytic
    have hh : v⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
    rw [abs_of_nonpos hh,← SignedOrbit.mirror_reciprocal]
    apply mirror_analytic
    have hv₁ : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
    have hv₂ : angleMirror v ≠ 0 := by simp [angleMirror,hf.1]
    have hv₃ : |(angleMirror v).im| ≤ (angleMirror v).re := by
      simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
    exact (e.setup.precise.base (mirror_based hb) hv₁ hv₂ hv₃ hi).2.2.analytic
  refine ⟨fun z hz => (beyond_analytic q ha _ (step hz)).comp
    (f := PrepetalCore.next) (x := z) analytic_next,fun _ hz => exact_on q (step hz),?_,?_⟩
  · intro z hz
    rw [comp_apply,entry,comp_apply,exact_on q (step hz)]
    exact q.projects _ (step hz)
  intro z hz
  rw [entry,comp_apply,exact_on q (step hz.1)]
  rw [add_sub_cancel_right] at hz
  exact e.outside hb hv hf hi ht q hz

theorem Deep.tower (e : Deep ε d l μ C δ R H L O T)
    (hp : Pair δ h V a s k v i) (hs : Sign s)
    (q : Lift s (band (|v⁻¹.re|-C+1))
      (surface T (restriction (O h V a s)) (O h V a s '' domainV) v i) Z) :
    Enter s (|v⁻¹.re|-C+1) R H
      (surface T (restriction (O h V a s)) (O h V a s '' domainV) v i) Z :=
  e.enter (e.setup.precise.parent hp.based hp.parent hp.nonzero hp.side hs).1.based
    hp.child hp.valid hp.sign hp.slope q

end LeanLibrary.PrepetalCone
