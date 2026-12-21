module

public import LeanLibrary.ComplexDynamics.ConicalChart.Visits

/-! ConicalChart — Cone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalChart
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

def cone (H : ℝ) : Set ℂ := {z | H+32*(|z.re|+4) < |z.im|}

theorem cone_open (H : ℝ) : IsOpen (cone H) :=
  isOpen_lt (by fun_prop) continuous_im.abs

theorem cut (z : ℂ) : ∃ k : ℤ, 2 ≤ (z+k).re ∧ (z+k).re < 3 := by
  refine ⟨2-⌊z.re⌋,?_⟩
  rw [add_re,intCast_re,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]

theorem in_entry (hz : z ∈ cone H) (hl : 2 ≤ (z+k).re) (hu : (z+k).re < 3) :
    z+(k:ℂ) ∈ LocalShift.entry H := by
  refine ⟨by linarith,by linarith,?_⟩
  rw [add_im,intCast_im,add_zero]
  unfold cone at hz
  simp only [mem_ofPred_eq] at hz
  linarith [abs_nonneg z.re]

theorem time_room (hz : z ∈ cone H) (h : z+(k:ℂ) ∈ LocalShift.entry H) :
    H+32*(k.natAbs:ℝ) ≤ |(z+k).im| := by
  rw [add_im,intCast_im,add_zero,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hl := h.1
  have hr := h.2.1
  rw [add_re,intCast_re] at hl hr
  change H+32*(|z.re|+4) < |z.im| at hz
  have ht : |(k:ℝ)| ≤ |z.re|+4 := abs_le.mpr
    ⟨by linarith [le_abs_self z.re],by linarith [neg_le_abs z.re]⟩
  linarith

structure Room (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B H : ℝ) : Prop where
  strip : LocalShift.Strip h a U B H
  depth : ∀ w ∈ LocalShift.entry H, ∀ n : ℕ, H+32*n ≤ |w.im| → Depth h a n (U w)

theorem Room.visit (d : Room h a U B H) (hz : z ∈ cone H)
    (ht : z+(k:ℂ) ∈ LocalShift.entry H) :
    Visit h a U H z k (sheet h a U H z) := by
  obtain ⟨y,hy⟩ := LocalShift.shifted (d.depth _ ht _ (time_room hz ht))
    (k := -k) (by simp)
  have he : Visit h a U H z k y := ⟨ht,hy⟩
  rwa [he.eq d.strip]

end LeanLibrary.ConicalChart
