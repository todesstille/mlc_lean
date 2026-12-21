module

public import LeanLibrary.ComplexDynamics.SignedCriticalChart.Digit

/-! SignedCriticalChart — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedCriticalChart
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

theorem steps {F : ℂ → ℂ} (b : Link h V a s m R H B U Y F)
    (hz : z ∈ box R H) (hu : z.re+n ≤ R) :
    Travel (twist h (turn a)) (PetalExtension.source V a) (n*m) (F z) (F (z+n)) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,add_zero]
    obtain ⟨_,_,_,hp⟩ := b.reads z hz
    exact ⟨rfl,fun _ hj => hp.path _ (by omega)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hu
    have hh : z+n ∈ box (R-1) H := by
      rw [box,mem_ofPred_eq,add_re,natCast_re,add_im,natCast_im,add_zero]
      exact ⟨by linarith [hz.1,Nat.cast_nonneg (α := ℝ) n],by linarith,hz.2.2⟩
    rw [Nat.succ_mul,Nat.cast_succ,← add_assoc]
    exact CylinderGerm.travel_add (ih (by linarith)) (b.branch.2.2.2 _ hh)

theorem marked_orbit (lk : Link h V a s m R H B U Y Z)
    (hh : 0 ≤ H) (hn : 1+(n:ℝ) ≤ R) :
    Travel (twist h (turn a)) (PetalExtension.source V a) (n*m)
      criticalValue (Z (1+n)) := by
  have he : (1:ℂ) ∈ box R H := by
    simp [box]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],hh⟩
  have hp := steps lk he (n := n) (by rwa [one_re])
  rwa [lk.branch.1] at hp

end LeanLibrary.SignedCriticalChart
