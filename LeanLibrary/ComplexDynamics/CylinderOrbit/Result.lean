module

public import LeanLibrary.ComplexDynamics.CylinderOrbit.Periodic

/-! Both restricted maps in the analytic class with marked lifts of all admissible lists. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderOrbit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CylinderGerm
open LeanLibrary.SectorAtlas LeanLibrary.FatouStrip LeanLibrary.PetalProjection
open LeanLibrary.TransitionGerm LeanLibrary.PeriodicLift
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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {p : PetalData f V} {F : ℂ → ℂ} {τ : ℕ → ℕ} {d i : ℕ}

variable {φ : ℂ → ℂ}

/-- Public restriction to the original model domain. -/
def domain (φ : ℂ → ℂ) (b : ℂ) := source (φ '' domainV) (-b)

theorem domain_sub_region (φ : ℂ → ℂ) (b : ℂ) : domain φ b ⊆ region φ b :=
  fun _ hx => image_mono ParabolicReturn.domain_sub hx

structure Output (p : PetalData f V) (s b : ℂ) (l : ℕ) (φ : ℂ → ℂ) : Prop where
  sign : Sign s
  normal : ParabolicReturn.Normalized φ
  fixed : renorm φ b 0 = 0
  jet : HasDerivAt (renorm φ b) (turn (-b)) 0
  steps : HasSteps p s (renorm φ b) (region φ b) l

theorem Output.base (d : Output p s b l φ) :
    Based (restriction φ) (φ '' domainV) := Or.inr ⟨φ,d.normal.represents,rfl⟩

theorem Output.analytic (d : Output p s b l φ) :
    AnalyticOnNhd ℂ (renorm φ b) (domain φ b) :=
  (analytic_region d.normal b).mono (domain_sub_region φ b)

theorem Output.on_domain (d : Output p s b l φ) :
    HasSteps p s (renorm φ b) (domain φ b) l :=
  fun x hx => d.steps x (domain_sub_region _ _ hx)

theorem Output.finite (d : Output p s b l φ)
    (ho : ∀ i < n, (renorm φ b)^[i] criticalValue ∈ domain φ b \ {0}) :
    ∃ τ, Walk p s (renorm φ b) l criticalValue criticalValue n τ :=
  critical d.sign d.on_domain ho

theorem Output.cycle (d : Output p s b l φ)
    (hr : Returns (renorm φ b) (domain φ b) x n) :
    ∃ a τ, Lift p s (renorm φ b) l a x n τ :=
  periodic d.sign d.on_domain d.analytic hr

theorem outputs {p : PetalData (twist h (turn a)) (source S a)} (d : Built h S a B l p)
    (hs : Sign s) : ∃ φ, Output p s (angle h a s) l φ := by
  obtain ⟨φ,hφ,h₁,h₂,h₃⟩ := CylinderGerm.steps d hs
  exact ⟨φ,hs,hφ,h₁,h₂,h₃⟩

/-- The constant is the actual width deficit. Both signs share the petal and
the flight depth. The angle radius is uniform over all normalized maps. -/
theorem analytic_returns :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0,
      ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
        ∃ p : PetalData (twist h (turn a)) (source S a),
          p.width = a⁻¹.re-C ∧ M ≤ p.width ∧ Realized h S a p ∧
          ∀ s, Sign s → ∃ φ, Output p s (angle h a s) l φ := by
  obtain ⟨C,hC,h⟩ := sector_atlas
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [h] with l hl
  intro M
  obtain ⟨δ,hδ,hd⟩ := hl M
  refine ⟨δ,hδ,?_⟩
  intro f S hf a ha hn hs
  obtain ⟨p,hp,d⟩ := hd f S hf a ha hn hs
  exact ⟨p,by linarith [d.width],hp,d.realized,fun _ hu => outputs d hu⟩

end LeanLibrary.CylinderOrbit
