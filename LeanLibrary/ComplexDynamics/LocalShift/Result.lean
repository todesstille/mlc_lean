module

public import LeanLibrary.ComplexDynamics.LocalShift.Germ

/-! LocalShift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocalShift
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

/-- Only cuts strictly inside the panel are used for the analytic charts. -/
def entry (H : ℝ) : Set ℂ := {z | 1 < z.re ∧ z.re < 4 ∧ H < |z.im|}

structure Strip (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B H : ℝ) : Prop where
  input : Input h a
  normal : NormalizedTransit.Normalized h a B U
  width : 4 ≤ B
  high : ∀ w ∈ entry H, U w ∈ localDisk

theorem Strip.inside (d : Strip h a U B H) (hw : w ∈ entry H) : w ∈ band B :=
  ⟨hw.1.le,hw.2.1.le.trans d.width⟩

theorem Strip.run (d : Strip h a U B H) (hz : z ∈ entry H) (hw : z+m ∈ entry H) :
    Trip h a m (U z) (U (z+m)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact stationary (d.high _ hz)
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc] at hw ⊢
    have hu := hw.2.1
    rw [add_re,one_re] at hu
    have hv : z+m ∈ entry H := by
      refine ⟨?_,by linarith,?_⟩
      · rw [add_re,natCast_re]
        linarith [hz.1,Nat.cast_nonneg (α := ℝ) m]
      simpa using hz.2.2
    have ha := (d.normal.abel _ (d.inside hv) _ (d.inside hw)).mpr rfl
    apply (ih hv).join
    refine ⟨by simpa using ha,?_⟩
    intro i hi
    interval_cases i
    · exact d.high _ hv
    · simpa only [iterate_one,ha] using d.high _ hw

theorem Strip.between (d : Strip h a U B H) (hz : z ∈ entry H) (hw : w ∈ entry H)
    (he : z+(k:ℂ) = w) : Shift h a k (U z) (U w) := by
  have aux {x y : ℂ} {j : ℤ} (hx : x ∈ entry H) (hy : y ∈ entry H)
      (hp : 0 ≤ j) (ht : x+(j:ℂ) = y) : Shift h a j (U x) (U y) := by
    have h' : x+(j.toNat:ℂ) = y := by rwa [← Int.cast_natCast,Int.toNat_of_nonneg hp]
    rw [← h'] at hy ⊢
    simpa only [Int.toNat_of_nonneg hp] using of_trip (d.run hx hy)
  rcases le_total 0 k with hp|hp
  · exact aux hz hw hp he
  have hh := aux hw hz (neg_nonneg.mpr hp) (by rw [← he,Int.cast_neg];ring)
  simpa only [neg_neg] using hh.symm

end LeanLibrary.LocalShift
