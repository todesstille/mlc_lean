module

public import LeanLibrary.ComplexDynamics.PassageLog.Drift

/-! PassageLog — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageLog
open LeanLibrary.PassageCrossing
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

def coord (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (N : ℕ) (z : ℂ) :=
  branch (a * extended h a W N z)

theorem cylinder_log (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (ht : |a⁻¹.im| ≤ ρ*a⁻¹.re) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hs : ‖fixedPt h a‖ ≤ 1) (hs' : fixedPt h a ≠ 0) :
    ContinuousOn (coord h a W N) (wide N) ∧ ∀ z ∈ wide N,
      projected h a W N z * Complex.exp (coord h a W N z) = fixedPt h a ∧
      |(coord h a W N z).im| ≤
        8*Real.pi + 4*ρ*(2+|Real.log ‖projected h a W N z‖|) := by
  refine ⟨branch_continuous.comp
    (continuousOn_const.mul (p.wide_analytic hn).continuousOn)
    (fun z hz => passage_cut p hn hz),?_⟩
  intro z hz
  have he := branch_exp (passage_cut p hn hz)
  have hh : projected h a W N z = fixedPt h a / den (a * extended h a W N z) := by
    simp [LiftPassage.projected,tau,den,CylinderProjection.factor,mul_assoc]
  rw [hh]
  refine ⟨?_,drift (passage_cut p hn hz) hs hs' hp (scaled_slope p hp ht hn hz)⟩
  rw [coord,← he,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end LeanLibrary.PassageLog
