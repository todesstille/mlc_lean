module

public import LeanLibrary.ComplexDynamics.CalibratedPanel.Frame

/-! CalibratedPanel — Result. -/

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

theorem Precise.rectangle (e : Precise ε d l μ C δ L O Y) (hb : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hv : v ∈ ball (0:ℂ) δ) (hv' : v ≠ 0) (hvr : |v.im| ≤ v.re) (hi : Sign i)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ)) (hk : k ≠ 0)
    (hR : 2 ≤ R) (hH : 3 ≤ H) (hw : R ≤ μ+1) (he : ε ≤ allowance)
    (he' : ε*(27+18*(R-1+H)) ≤ 3) {g : ℂ → ℂ} (p : Principal h S g) :
    let φ := O h S a s
    let T := Y (restriction φ) (φ '' domainV) v i
    CriticalChartBox.Realized h S a k.natAbs R H (CriticalChartStep.chart a s g (Y h S a s) T) := by
  obtain ⟨hφ,E,hq,hg,hm,N,t,r,ht,hf,hsa⟩ := e.parent hb ha hn hr hs
  obtain ⟨hc,hm',c'⟩ := e.base hφ.based hv hv' hvr hi
  have hc' := (e.base hb ha hn hr hs).2.2
  exact CriticalChartBox.physical_box hc' p hq hg hf hm ht hsa hc hd hu hk
    c'.toNormalized (by linarith) (e.approx hφ.based hv hv' hvr hi hR hH hw he he')

end LeanLibrary.CalibratedPanel
