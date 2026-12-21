module

public import LeanLibrary.ComplexDynamics.LogarithmicCover.Result

/-! The critically marked physical chart on the full signed band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalBand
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

/-- Physical information retained even where the principal child logarithm
has wound around the origin. -/
structure Realized (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (m : ℕ) (B P R : ℝ)
    (U Y F : ℂ → ℂ) : Prop where
  size : 3 ≤ R
  width : R ≤ P
  mark : F 1 = criticalValue
  holomorphic : AnalyticOnNhd ℂ F (band P)
  injective : InjOn F (box R R)
  step : ∀ z ∈ band (P-1), Travel (twist h (turn a)) (PetalExtension.source V a)
      m (F z) (F (z+1))
  reads : ∀ z ∈ band P, ∃ w ∈ band B, project a s w = Y z ∧
    ∃ k : ℤ, Motion (twist h (turn a)) (PetalExtension.source V a) k (F z) (U w)
  central : ∀ z ∈ box R R, ∃ w ∈ band B, project a s w = Y z ∧
    Travel (twist h (turn a)) (PetalExtension.source V a) 1 (F z) (U w)

theorem translated (hs : Sign s) (x : ℂ) (k : ℤ) :
    liftPoint s (x+k) = liftPoint s x := by
  have hu : Complex.exp (ChildLift.factor s * k) = 1 := by
    have hh := Complex.exp_int_mul_two_pi_mul_I k
    rcases hs with rfl|rfl
    · simpa [ChildLift.factor,kappa,mul_comm (k:ℂ)] using hh
    · simpa [ChildLift.factor,kappa,mul_comm (k:ℂ),Complex.exp_neg] using congrArg Inv.inv hh
  change criticalValue * Complex.exp (ChildLift.factor s * (x+k)) = _
  rw [mul_add,Complex.exp_add,hu,mul_one]
  rfl

theorem motion_exterior {D₀ : Set ℂ} {P₀ : Prop}
    (b : Motion f V k x y) (hx : Exterior f V D₀ P₀) : y ∈ D₀ ↔ x ∈ D₀ := by
  rcases b with ⟨_,_,ht⟩|⟨_,_,ht⟩
  · rw [← ht.endpoint]
    exact hx.inv.orbit (fun j hj => (ht.path j hj.le).1)
  rw [← ht.endpoint]
  exact (hx.inv.orbit (fun j hj => (ht.path j hj.le).1)).symm

theorem Realized.exterior {D₀ : Set ℂ} {P₀ : Prop}
    (lk : Realized h V a s m (|a⁻¹.re|-C+1) P R (surface T h V a s) Y Z)
    (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hw : turn a ∈ FixedPointSplitting.window)
    (ht : sector a) (hs : Sign s) (hμ : 2 < μ)
    (hx : Exterior (twist h (turn a)) (PetalExtension.source V a) D₀ P₀)
    (hz : z ∈ band P) : Y z ∈ output T h V a s D₀ ↔ Z z ∈ D₀ := by
  obtain ⟨w,hw',he,k,hf⟩ := lk.reads z hz
  have hh := (ExteriorCylinder.descend e.pick hb ha hw ht hs hμ hx).2 w hw'
  rw [he] at hh
  exact hh.trans (motion_exterior hf hx)

end LeanLibrary.PhysicalBand
