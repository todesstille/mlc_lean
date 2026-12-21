module

public import LeanLibrary.ComplexDynamics.PhysicalBand.Signed

/-! PhysicalBand — Result. -/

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
theorem digit {A : ℝ} {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ}
    (e : Precise ε d l μ C δ L O T)
    (b : Selection A (ConicalTravel.threshold d) R ε) (hw : R ≤ μ)
    (hdc : UniformChildSlope.Bound T C δ A (1/256))
    (hb : DigitReturn.DiskFamily F Ω r)
    (hr : SmallAngles r) (hd : r ≤ δ) (hs : Sign s) (hk : DigitChart.Large r (k:ℂ))
    (hv : v ∈ ball (0:ℂ) r) (hv' : sector v) (hi : Sign i)
    (hvt : TiltedAngle v) :
    let a := DigitReturn.parameter F r s k v
    ∃ Z, Realized (F a) (Ω a) a s k.natAbs (|a⁻¹.re|-C+1) (|v⁻¹.re|-C+1) R
      (surface T (F a) (Ω a) a s) (childPoint O T (F a) (Ω a) a s v i) Z := by
  have h₀ := DigitReturn.change hr hb.holomorphic hs hk
  have h₁ := ball_subset_ball (half_le_self hr.pos.le) (h₀.maps hv)
  have h₂ : k ≠ 0 := by
    intro h
    have hh := hk.big
    norm_num [h] at hh
  exact PhysicalBand.signed e b hw hdc (hb.based _ h₁) (ball_subset_ball hd h₁) (h₀.sectorial _ hv) hs
    (ball_subset_ball hd hv) hv' hi hvt (h₀.output _ hv) (orientation hs hk (h₀.reciprocal _ hv))
    h₂

theorem Realized.box_link (p : Realized h V a s m B P R U Y Z) :
    Link h V a s m R R B U Y Z := by
  refine ⟨⟨p.mark,p.holomorphic.mono (box_band p.width),p.injective,
    fun z hz => p.step z (box_band (by linarith [p.width]) hz)⟩,p.central⟩

theorem Realized.steps (p : Realized h V a s m B P R U Y Z)
    (hz : z ∈ band P) (hu : z.re+n ≤ P) :
    Travel (twist h (turn a)) (PetalExtension.source V a) (n*m) (Z z) (Z (z+n)) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,add_zero]
    obtain ⟨_,_,_,_,hh⟩ := p.reads z hz
    refine ⟨rfl,fun _ hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,iterate_zero_apply]
    rcases hh with ⟨_,_,h⟩|⟨i,_,h⟩
    · exact h.path 0 (Nat.zero_le _)
    · rw [← h.endpoint];exact h.path i le_rfl
  | succ n ih =>
    rw [Nat.cast_succ] at hu
    have hh : z+n ∈ band (P-1) := by
      change 1 ≤ (z+n).re ∧ (z+n).re ≤ P-1
      rw [add_re,natCast_re]
      constructor <;> linarith [show 1 ≤ z.re from hz.1,Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.succ_mul,Nat.cast_succ,← add_assoc]
    exact CylinderGerm.travel_add (ih (by linarith)) (p.step _ hh)

end LeanLibrary.PhysicalBand
