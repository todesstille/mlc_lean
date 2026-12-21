module

public import LeanLibrary.ComplexDynamics.CriticalUnion.Result

/-! A holomorphic lift at both edges of an unbounded band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandContinuation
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

def clamp (B : ℝ) (z : ℂ) : ℂ := ↑(max 1 (min B z.re)) + z.im * I

theorem clamp_band (hB : 1 ≤ B) (z : ℂ) : clamp B z ∈ band B := by
  have he : (clamp B z).re = max 1 (min B z.re) := by simp [clamp]
  change 1 ≤ (clamp B z).re ∧ (clamp B z).re ≤ B
  rw [he]
  exact ⟨le_max_left _ _,max_le hB (min_le_left _ _)⟩

theorem clamp_id (hz : z ∈ band B) : clamp B z = z := by
  rw [clamp,min_eq_right hz.2,max_eq_right hz.1]
  exact re_add_im z

theorem clamp_cont (B : ℝ) : Continuous (clamp B) := by unfold clamp; fun_prop

def beyond (s : ℂ) (B : ℝ) (Y Z : ℂ → ℂ) (z : ℂ) :=
  Complex.log (Y z/Y (clamp B z)) / ChildLift.factor s + Z (clamp B z)

theorem avoids (q : Lift s A Y Z) (hz : z ∈ A) : Y z ≠ 0 := by
  rw [← q.projects z hz]
  exact mul_ne_zero (by norm_num [criticalValue]) (Complex.exp_ne_zero _)

theorem exact_on (q : Lift s (band B) Y Z) : EqOn (beyond s B Y Z) Z (band B) := by
  intro z hz
  simp [beyond,clamp_id hz,div_self (avoids q hz)]

end LeanLibrary.BandContinuation
