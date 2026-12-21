module

public import LeanLibrary.ComplexDynamics.PrepetalTube.Prepare

/-! PrepetalTube — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalTube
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

def readOn (s : ℂ) (g : ℂ → ℂ) (A : Set ℂ) :=
  liftPoint s ∘ invFunOn g A

theorem read_analytic (c : ConicalTube.Chart g A) :
    AnalyticOnNhd ℂ (readOn s g A) (g '' A) := by
  rintro _ ⟨x,hx,rfl⟩
  have ha (w : ℂ) : AnalyticAt ℂ (liftPoint s) w :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  exact (ha _).comp (c.inverse hx).1

structure Exit (s : ℂ) (P R : ℝ) (Y F g : ℂ → ℂ) (A : Set ℂ) : Prop where
  chart : ConicalTube.Chart g A
  hits : MapsTo (F ∘ PrepetalCore.next) (endSet R (P-1)) (g '' A)
  reading : EqOn (readOn s g A ∘ (F ∘ PrepetalCore.next)) (Y ∘ PrepetalCore.next)
    (endSet R (P-1))

theorem Packed.tower (e : Packed ε d l μ C δ R H L O T)
    (hp : Pair δ h V a s k v i) (hs : Sign s)
    (b : Linked h V a s k.natAbs (a⁻¹.re-C+1) (|v⁻¹.re|-C+1) R (ConicalTravel.threshold d)
      G (T h V a s) (surface T (restriction (O h V a s)) (O h V a s '' domainV) v i) Z f) :
    let P := |v⁻¹.re|-C+1
    let g := joint h a G (T h V a s) (ConicalTravel.threshold d)
    let A := tube s (ConicalTravel.threshold d) (cost d.J) (Z '' band P)
    Exit s P R (surface T (restriction (O h V a s)) (O h V a s '' domainV) v i) f g A := by
  have t := e.deep.setup.precise
  have r := ConicalTube.calibrated t hp.based hp.parent hp.nonzero hp.side hs e.minimum
  have h₁ := (t.base hp.based hp.parent hp.nonzero hp.side hs).2.1
  have h₂ := (t.parent hp.based hp.parent hp.nonzero hp.side hs).1.based
  have hn := e.narrow h₂ hp.child hp.valid hp.sign hp.slope b.lift
  have hc := r.chart b.clear b.principal (cost_nonneg d.J)
    (by linarith [e.broad,e.deep.setup.width]) hs hn
  have he := e.deep.tower hp hs b.lift
  have hm := e.inside he
  refine ⟨hc,?_,?_⟩
  · intro z hz
    refine ⟨_,hm hz,?_⟩
    rw [comp_apply,b.factors (PrepetalCone.step hz.1),he.agrees hz.1]
    rfl
  intro z hz
  simp only [comp_apply,readOn,b.factors (PrepetalCone.step hz.1)]
  have hx := hm hz
  rw [he.agrees hz.1,comp_apply] at hx
  rw [hc.injective.leftInvOn_invFunOn hx]
  exact b.lift.projects _ (PrepetalCone.step hz.1)

end LeanLibrary.PrepetalTube
