module

public import LeanLibrary.ComplexDynamics.CalibratedPanel.Build

/-! CalibratedPanel — Choose. -/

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

variable {L : (ℂ → ℂ) → ℂ → ℂ} {Y O : Operator}

structure Precise (ε : ℝ) (d : Profile) (l : ℕ) (μ C δ : ℝ)
    (L : (ℂ → ℂ) → ℂ → ℂ) (R Y : Operator) : Prop where
  setup : Fine d l μ C δ ε
  label : ∀ h ∈ NearParabolicFamily.baseClass, PetalMotion.Label h (L h)
  data : ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
    ∀ s, Sign s → ∃ N t, Fits d.C a N ∧
      Calibrated d h S a s l (a⁻¹.re-C) N t (L h) (Y h S a s) (R h S a s) ε

theorem precise (b : Fine d l μ C δ ε) : ∃ L R Y, Precise ε d l μ C δ L R Y := by
  choose! L hL using fun h (hf : h ∈ NearParabolicFamily.baseClass) => PetalMotion.labels hf
  have avail (h S) (hf : Based h S) (a) (ha : a ∈ ball (0:ℂ) δ)
      (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (s) (hs : Sign s) :
      ∃ U φ N t, Fits d.C a N ∧ Calibrated d h S a s l (a⁻¹.re-C) N t (L h) U φ ε := by
    obtain ⟨_,_,⟨N,hN⟩,hp⟩ := b.supply h S hf a ha hn hr
    obtain ⟨t,U,φ,hx⟩ := (hp N hN).2 _ (hL h hf.base) s hs
    exact ⟨U,φ,N,t,hN,hx⟩
  choose! Y R hy using avail
  exact ⟨L,R,Y,b,hL,hy⟩


theorem Precise.pick (e : Precise ε d l μ C δ L O Y) : Pick d l μ C δ L O Y := by
  refine ⟨e.setup.scheme,e.label,?_⟩
  intro h S hb a ha hn hr s hs
  obtain ⟨N,t,hN,hp⟩ := e.data _ _ hb _ ha hn hr _ hs
  exact ⟨N,t,hN,hp.setup⟩

theorem Precise.approx (e : Precise ε d l μ C δ L O Y) (hb : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hR : 2 ≤ R) (hH : 3 ≤ H) (hw : R ≤ μ+1) (he : ε ≤ allowance)
    (he' : ε*(27+18*(R-1+H)) ≤ 3) : CriticalChartBox.Approx h (Y h S a s) R H := by
  obtain ⟨N,t,_,hp⟩ := e.data _ _ hb _ ha hn hr _ hs
  obtain ⟨g,j,hg,hj,heq⟩ := (e.label h hb.base).shape
  refine ⟨hR,hH,g,j,ε,hg,hj,he,he',?_⟩
  have hm := (e.setup.supply h S hb a ha hn hr).2.1
  intro z hz
  rw [← heq]
  exact (hp.error _ (CriticalChartBox.box_band (by linarith : R ≤ a⁻¹.re-C+1) hz)).le

end LeanLibrary.CalibratedPanel
