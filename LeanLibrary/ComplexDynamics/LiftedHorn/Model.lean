module

public import LeanLibrary.ComplexDynamics.CommonPetal.Result

/-! Projected flight in the cusp normalization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftedHorn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.HolomorphicCollar
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

open LeanLibrary.FamilyReturn
variable {d : Profile} {φ : ℂ → ℂ} {δ μ : ℝ} {Ω : ℂ → Set ℂ}

open LeanLibrary.CommonPetal

open LeanLibrary.LiftedFamily LeanLibrary.HyperbolicComponents
variable {η₁ : ℂ}

/-- The projective change sends the marked value to one. -/
def project (φ : ℂ → ℂ) (η₁ y : ℂ) :=
  restriction φ (η₁ * (criticalValue * y)) / criticalValue

def domain (φ : ℂ → ℂ) (η₁ : ℂ) :=
  {y : ℂ | η₁ * (criticalValue * y) ∈ φ '' collar}

def physicalPoint (a : ℂ) (U : ℂ → ℂ) := affine a ∘ U

theorem upper (w : ℂ) : cylinder 1 w = turn w := by
  simp [cylinder,CylinderProjection.factor,turn]

theorem cv_ne : criticalValue ≠ 0 := by norm_num [criticalValue]

theorem project_zero (hφ : ParabolicReturn.Normalized φ) (η₁ : ℂ) :
    project φ η₁ 0 = 0 ∧ HasDerivAt (project φ η₁) η₁ 0 := by
  have hc : HasDerivAt (restriction φ) 1 0 :=
    (hφ.fixed.2 ▸ (hφ.return_analytic _ ⟨0,collar_zero,hφ.map_zero⟩).differentiableAt.hasDerivAt)
  have he := ((hasDerivAt_id' (0:ℂ)).const_mul criticalValue).const_mul η₁
  refine ⟨by simp [project,hφ.fixed.1],?_⟩
  have hd := ((show HasDerivAt (restriction φ) 1 (η₁*(criticalValue*0)) by
    simpa using hc).comp (0:ℂ) he).div_const criticalValue
  rw [one_mul,mul_one,mul_div_cancel_right₀ _ cv_ne] at hd
  exact hd

theorem project_analytic (hφ : ParabolicReturn.Normalized φ) (η₁ : ℂ) :
    AnalyticOnNhd ℂ (project φ η₁) (domain φ η₁) := by
  intro y hy
  exact ((hφ.return_analytic _ (show η₁ * (criticalValue*y) ∈ φ '' collar from hy)).comp
    (f := fun z => η₁ * (criticalValue*z)) (analyticAt_const.fun_mul
      (analyticAt_const.fun_mul analyticAt_id))).div_const

end LeanLibrary.LiftedHorn
