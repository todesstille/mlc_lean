module

public import LeanLibrary.ComplexDynamics.CalibratedPanel.Choose

/-! CalibratedPanel — Frame. -/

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

variable {L : (ℂ → ℂ) → ℂ → ℂ} {Y O : Operator} {i : ℂ}

theorem Precise.base (e : Precise ε d l μ C δ L O Y) (hb : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s) :
    Input h a ∧ μ ≤ a⁻¹.re-C ∧ Clear h a (a⁻¹.re-C+1) (Y h S a s) := by
  obtain ⟨_,_,_,hp⟩ := e.data _ _ hb _ ha hn hr _ hs
  obtain ⟨_,_,hf⟩ := hp.frame
  exact ⟨hf.ready.data.1,(e.setup.supply h S hb a ha hn hr).2.1,hp.setup.panel.clear⟩

theorem Precise.parent (e : Precise ε d l μ C δ L O Y) (hb : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s) :
    ParabolicReturn.Normalized (O h S a s) ∧
    ∃ E, Full h (source S a) a s (Y h S a s) (a⁻¹.re-C+1) l E ∧
    Rotated s (angle h a s) (PerturbedAtlas.projection s E) (O h S a s) ∧ d.n ≤ l ∧
    ∃ N t r, 10000*(r+l) ≤ a⁻¹.re ∧
      Frame h (source S a) a (Y h S a s) (a⁻¹.re-C+1) r d.n d.H d.D (initial h a d.R) N t ∧
      Samples h a s d.n d.H d.D (initial h a d.R) N t (O h S a s) := by
  obtain ⟨N,t,_,hp⟩ := e.data _ _ hb _ ha hn hr _ hs
  obtain ⟨r,hu,hf⟩ := hp.frame
  obtain ⟨E,he,hg⟩ := hp.setup.panel.atlas
  exact ⟨hg.normal,E,he,hg,hp.length,N,t,r,hu,hf,hp.setup.produced.2.2⟩

theorem operators (hr : 2 ≤ R) (hh : 3 ≤ H) :
    ∃ ε > 0, ε ≤ allowance ∧ ε*(27+18*(R-1+H)) ≤ 3 ∧
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∃ d L O Y, Precise ε d l M C δ L O Y := by
  have hp := allowance_pos
  have hl : 0 < 27+18*(R-1+H) := by linarith
  let ε := min allowance (3/(27+18*(R-1+H)))
  have he : 0 < ε := lt_min hp (by positivity)
  have he' : ε ≤ allowance := min_le_left _ _
  obtain ⟨C,hC,hc⟩ := fine he he'
  refine ⟨ε,he,he',(le_div_iff₀ hl).mp (min_le_right _ _),C,hC,?_⟩
  filter_upwards [hc] with l h M
  obtain ⟨δ,hδ,d,hd⟩ := h M
  exact ⟨δ,hδ,d,precise hd⟩

end LeanLibrary.CalibratedPanel
