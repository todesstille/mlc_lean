module

public import LeanLibrary.ComplexDynamics.ConicalChart.Result

/-! Exact agreement on the two ends of the critical strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalUnion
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

def high (H : ℝ) : Set ℂ := {z | H+32*(|z.re|+7) < |z.im|}
def middle : Set ℂ := {z | narrow z}
def cover (H : ℝ) := middle ∪ high H

def joint (h : ℂ → ℂ) (a : ℂ) (G U : ℂ → ℂ) (H : ℝ) (z : ℂ) :=
  if |z.re| < 1 then criticalLift a G U z else ConicalChart.sheet h a U H (z+1)

theorem high_open (H : ℝ) : IsOpen (high H) :=
  isOpen_lt (by fun_prop) continuous_im.abs

theorem middle_open : IsOpen middle :=
  isOpen_lt continuous_re.abs continuous_const

theorem cover_open (H : ℝ) : IsOpen (cover H) :=
  middle_open.union (high_open H)

theorem high_cone (hz : z ∈ high H) : z+1 ∈ cone H := by
  change H+32*(|z.re|+7) < |z.im| at hz
  change H+32*(|(z+1).re|+4) < |(z+1).im|
  rw [add_re,one_re,add_im,one_im,add_zero]
  linarith [abs_add_le z.re 1, abs_one (α := ℝ)]

def row (t : ℝ) : Set ℂ := {z | |z.re| < 1 ∧ z.im = t}

theorem convex_row (t : ℝ) : Convex ℝ (row t) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb he
  rw [row,mem_ofPred_eq,add_re,add_im,smul_re,smul_re,smul_im,smul_im,hx',hy']
  refine ⟨?_,by rw [← add_smul,he,one_smul]⟩
  simp only [smul_eq_mul]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with hh|hh
  · subst a
    norm_num at he
    simpa [he] using hy
  linarith [mul_lt_mul_of_pos_left hx hh,mul_le_mul_of_nonneg_left hy.le hb]

end LeanLibrary.CriticalUnion
