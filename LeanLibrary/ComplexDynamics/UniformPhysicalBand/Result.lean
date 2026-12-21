module

public import LeanLibrary.ComplexDynamics.UniformPhysicalBand.Supply

/-! UniformPhysicalBand — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformPhysicalBand
open LeanLibrary.PhysicalBand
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

theorem tilt (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (hv : v ∈ ball (0:ℂ) δ) (hf : sector v) (hc : 0 < C) (hh : 256*H ≤ μ)
    (ht : |v⁻¹.im| ≤ H) : TiltedAngle v := by
  apply ht.trans
  by_cases hp : 0 < v.re
  · have hr := e.setup.supply _ _ hb _ hv hf.1 (by simpa [abs_of_pos hp] using hf.2)
    linarith [hr.2.1,le_abs_self v⁻¹.re]
  have ha : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
  have hn : angleMirror v ≠ 0 := by simp [angleMirror,hf.1]
  have hr : |(angleMirror v).im| ≤ (angleMirror v).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have hh' := (e.setup.supply _ _ (mirror_based hb) _ ha hn hr).2.1
  rw [mirror_reciprocal] at hh'
  linarith [neg_le_abs v⁻¹.re]

theorem Setup.digit {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ}
    (b : Setup ε d l μ C δ R L O T) (hc : 0 < C) (hh : 256*H ≤ μ)
    (hb : DigitReturn.DiskFamily F Ω r)
    (hr : SmallAngles r) (hd : r ≤ δ) (hs : Sign s) (hk : DigitChart.Large r (k:ℂ))
    (hv : v ∈ ball (0:ℂ) r) (hf : sector v) (hi : Sign i) (ht : |v⁻¹.im| ≤ H) :
    let a := DigitReturn.parameter F r s k v
    ∃ Z, PhysicalBand.Realized (F a) (Ω a) a s k.natAbs (|a⁻¹.re|-C+1) (|v⁻¹.re|-C+1) R
      (surface T (F a) (Ω a) a s) (childPoint O T (F a) (Ω a) a s v i) Z := by
  obtain ⟨_,hA,hT⟩ := b.choices
  exact PhysicalBand.digit b.precise hA b.width hT hb hr hd hs hk hv hf hi
    (tilt b.precise (hb.based _ hv) (ball_subset_ball hd hv) hf hc hh ht)

end LeanLibrary.UniformPhysicalBand
