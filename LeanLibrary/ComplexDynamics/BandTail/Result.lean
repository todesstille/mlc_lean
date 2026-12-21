module

public import LeanLibrary.ComplexDynamics.BandTail.Signed

/-! BandTail — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandTail
open LeanLibrary.HighSheetLimit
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

def threshold (d : Profile) (r : ℝ) :=
  tol (ConicalTravel.threshold d) (cost d.J) r

def exterior (d : Profile) (r R : ℝ) :=
  outer (ConicalTravel.threshold d) (cost d.J) r R

def loss (d : Profile) (r : ℝ) := trim (threshold d r)

theorem positive (d : Profile) (r : ℝ) : 0 < threshold d r :=
  LogarithmicCover.positive _ _

/-- The extra right truncation can be chosen after the radius of the
outgoing inverse is known. The operator T and the strip do not change. -/
theorem into_disk (e : Packed ε d l μ C δ R H L O T)
    (hp : Pair δ h V a s k v i) (hs : Sign s)
    (b : Linked h V a s k.natAbs (a⁻¹.re-C+1) (|v⁻¹.re|-C+1) R (ConicalTravel.threshold d)
      G (T h V a s) (surface T (restriction (O h V a s)) (O h V a s '' domainV) v i) Z f)
    (hr : 0 < r) (ha : 120*‖a‖ ≤ r) (hv : 120*‖v‖ ≤ threshold d r) :
    MapsTo (f ∘ PrepetalCore.next)
      (endSet (exterior d r R) (|v⁻¹.re|-C+1-1-loss d r)) (ball (0:ℂ) r) := by
  intro z hz
  obtain ⟨hl,hu⟩ := restrict hz
  have hw := PrepetalCone.step hl.1
  have ht := e.deep.setup.precise
  have hb := (ht.parent hp.based hp.parent hp.nonzero hp.side hs).1.based
  have hn := e.narrow hb hp.child hp.valid hp.sign hp.slope b.lift
  have hy := signed_tail ht hb hp.child hp.valid hp.sign e.minimum (positive d r) hv hu
  have h₀ : (1:ℂ) ∈ band (|v⁻¹.re|-C+1) :=
    ⟨AttractingSector.one_mem,by rw [one_re];linarith [b.located.width,b.located.large]⟩
  have hd := hn _ (mem_image_of_mem Z hw) _ (mem_image_of_mem Z h₀)
  rw [b.lift.mark,zero_re,zero_im,sub_zero,sub_zero] at hd
  have hx : Z (PrepetalCore.next z) ∈ CriticalUnion.high
      (ConicalTravel.threshold d + margin r) := by
    by_contra he
    have hh := low_bound (A := cost d.J) b.lift hw (by linarith) he
    exact hy.not_ge hh
  rw [mem_ball,dist_zero_right,comp_apply,b.factors hw,comp_apply]
  exact HighSheetLimit.small b.room b.clear b.principal hr ha hx

end LeanLibrary.BandTail
