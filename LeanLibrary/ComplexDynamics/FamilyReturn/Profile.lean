module

public import LeanLibrary.ComplexDynamics.HolomorphicCollar.Result

/-! Open auxiliary time windows with a common width deficit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FamilyReturn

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

/-- Both boundaries are strict so one time works throughout a parameter neighborhood. -/
def Fits (C : ℝ) (a : ℂ) (N : ℕ) :=
  a⁻¹.re-C-2 < (N:ℝ) ∧ (N:ℝ) < a⁻¹.re-C

theorem fits_some (ht : 2 ≤ a⁻¹.re-C) : ∃ N, Fits C a N := by
  refine ⟨⌊a⁻¹.re-C-1/2⌋₊,?_,?_⟩
  · linarith [Nat.lt_floor_add_one (a⁻¹.re-C-1/2)]
  · linarith [Nat.floor_le (show 0 ≤ a⁻¹.re-C-1/2 by linarith)]

structure Profile where
  D₀ : ℝ
  r₀ : ℝ
  R₀ : ℝ
  η : ℝ
  ρ : ℝ
  D : ℝ
  R : ℝ
  J : ℕ
  n : ℕ
  H : ℝ
  C : ℝ

def Produced (d : Profile) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (l : ℕ) (B : ℝ)
    (N : ℕ) (t : ℂ) (φ : ℂ → ℂ) :=
  Mark h a (projected h a (initial h a d.R) N) N d.J t ∧
  Active h V a s l B φ ∧ Samples h a s d.n d.H d.D (initial h a d.R) N t φ

structure Program (d : Profile) (l : ℕ) (M C δ : ℝ) : Prop where
  setup : Parameters d.D₀ d.r₀ d.R₀ d.η d.ρ d.D d.R
  small : δ ≤ d.r₀
  supply : ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
    32*d.R ≤ a⁻¹.re ∧ M ≤ a⁻¹.re-C ∧ (∃ N, Fits d.C a N) ∧
    ∀ N, Fits d.C a N → (N:ℝ)+reserve d.R d.D ≤ a⁻¹.re ∧
      ∀ s, Sign s → ∃ t φ, Produced d h S a s l (a⁻¹.re-C) N t φ

theorem framed (q : Parameters D₀ r₀ R₀ η ρ D R)
    (c : Budget R C J r n) (hb : Based h S) (ha : a ∈ ball (0:ℂ) r₀)
    (hn : a ≠ 0) (hs : |a.im| ≤ a.re)
    (ht : 32*R ≤ a⁻¹.re) (hwide : 10000*r ≤ a⁻¹.re) (hc : 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re)
    (hN : a⁻¹.re-C-2 ≤ (N:ℝ)) (hj : J+2 ≤ N) (hu : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (he : B = a⁻¹.re-(C+J+3)) (hw : 3 ≤ B)
    (hm : Mark h a (projected h a (initial h a R) N) N J t)
    (hd : Transport h Z a t (projected h a (initial h a R) N) U N (J+1) B ε)
    (hU : NormalizedTransit.Normalized h a B U) :
    Frame h (source S a) a U B r n (threshold D n (markSize J)) D (initial h a R) N t := by
  have hpos := SectorAtlas.positive hn hs
  have p := q.start hb.base ha ⟨hn,hs.trans (le_abs_self _)⟩ ht
  have hθ := (theta_mono (a := a) q.exclusion).trans (q.setup.provides h hb.base a ha hn).valid
  obtain ⟨hsp,hwin,hbnd,hk⟩ := c.fit hwide hc hN hj hm
  rw [← he] at hsp
  exact ⟨_,_,_,_,_,_,p,hu,hθ,hd,hsp,hwin,hbnd,q.setup.size.le.trans q.exclusion,
    hk,by linarith,SectorAtlas.include_disk hb p.control.input,hpos,hU,rfl⟩

end LeanLibrary.FamilyReturn
