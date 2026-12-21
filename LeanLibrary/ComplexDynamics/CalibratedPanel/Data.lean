module

public import LeanLibrary.ComplexDynamics.CriticalChartBox.Result

/-! Marked frames and arbitrary accuracy in the choice of operators. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CalibratedPanel
open LeanLibrary.CommonPetal LeanLibrary.CoherentPanel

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

theorem compare (hd : Transport h Z a t W U N J B ε) :
    Transport h Z a t W U N J B allowance :=
  ⟨hd.base,hd.model,hd.angle,le_rfl,hd.analytic,hd.inside,hd.image,
    fun _ hz _ hi => (hd.tracks _ hz _ hi).trans_le hd.accuracy⟩

structure Calibrated (d : Profile) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ)
    (l : ℕ) (B : ℝ) (N : ℕ) (t : ℂ) (Z U φ : ℂ → ℂ) (ε : ℝ) : Prop where
  setup : Prepared d h V a s l B N t Z U φ
  error : ∀ w ∈ band (B+1), ‖U w - Z w‖ < ε
  length : d.n ≤ l
  frame : ∃ r, 10000*(r+l) ≤ a⁻¹.re ∧
    Frame h (source V a) a U (B+1) r d.n d.H d.D (initial h a d.R) N t

structure Fine (d : Profile) (l : ℕ) (M C δ ε : ℝ) : Prop where
  setup : Parameters d.D₀ d.r₀ d.R₀ d.η d.ρ d.D d.R
  small : δ ≤ d.r₀
  supply : ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
    32*d.R ≤ a⁻¹.re ∧ M ≤ a⁻¹.re-C ∧ (∃ N, Fits d.C a N) ∧
    ∀ N, Fits d.C a N → (N:ℝ)+reserve d.R d.D ≤ a⁻¹.re ∧
      ∀ Z, PetalMotion.Label h Z → ∀ s, Sign s →
        ∃ t U φ, Calibrated d h S a s l (a⁻¹.re-C) N t Z U φ ε

theorem Fine.scheme (q : Fine d l μ C δ ε) : Scheme d l μ C δ := by
  refine ⟨q.setup,q.small,?_⟩
  intro h S hb a ha hn hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := q.supply h S hb a ha hn hs
  refine ⟨h₁,h₂,h₃,fun N hN => ⟨(h₄ N hN).1,?_⟩⟩
  intro Z hZ s hsign
  obtain ⟨t,U,φ,hp⟩ := (h₄ N hN).2 Z hZ s hsign
  exact ⟨t,U,φ,hp.setup⟩

end LeanLibrary.CalibratedPanel
