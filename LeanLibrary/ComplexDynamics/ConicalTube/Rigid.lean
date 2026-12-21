module

public import LeanLibrary.ComplexDynamics.ConeCoincidence.Result

/-! Univalence on narrow high sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalTube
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

variable {A₀ : ℝ}

structure Rigid (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B H : ℝ) (J : ℕ) : Prop where
  room : ConicalChart.Room h a U B H
  high : 0 ≤ H
  limit : ∀ {x y : ℂ} {k : ℤ}, x ∈ LocalShift.entry H → y ∈ LocalShift.entry H →
    H+32*k.natAbs ≤ |x.im| → Shift h a k (U x) (U y) →
    |x.im-y.im| ≤ 4*J+20+8*(k.natAbs:ℝ)

theorem Rigid.positive (d : Rigid h a U B H J)
    (hx : x ∈ LocalShift.entry H) (hy : y ∈ LocalShift.entry H)
    (hs : Shift h a k (U x) (U y)) (hp : 0 ≤ k) (hb : 4+(k.natAbs:ℝ) ≤ B) :
    x+(k:ℂ) = y := by
  have hr := d.room.strip
  have ha := hr.inside hx
  have hw : x+(k.natAbs:ℂ) ∈ band B := by
    refine ⟨show 1 ≤ _ by rw [add_re,natCast_re];linarith [hx.1,Nat.cast_nonneg (α := ℝ) k.natAbs],?_⟩
    rw [add_re,natCast_re]
    linarith [hx.2.1]
  have he := (travel_band hr.normal (mapsTo_univ U _) ha hw rfl).endpoint
  have ht := (hs.forward hr.input (Int.natAbs_of_nonneg hp).symm).last
  rw [← Int.natAbs_of_nonneg hp,Int.cast_natCast]
  exact hr.normal.univalent hw (hr.inside hy) (he.symm.trans ht)

theorem Rigid.recover (d : Rigid h a U B H J)
    (hx : x ∈ LocalShift.entry H) (hy : y ∈ LocalShift.entry H)
    (hs : Shift h a k (U x) (U y)) (hb : 4+(k.natAbs:ℝ) ≤ B) :
    x+(k:ℂ) = y := by
  rcases le_total 0 k with hp|hp
  · exact d.positive hx hy hs hp hb
  have he := d.positive hy hx hs.symm (neg_nonneg.mpr hp) (by rwa [Int.natAbs_neg])
  rw [Int.cast_neg] at he
  rw [← he]
  ring

end LeanLibrary.ConicalTube
