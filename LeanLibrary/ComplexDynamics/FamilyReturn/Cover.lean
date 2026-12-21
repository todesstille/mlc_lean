module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Uniform

/-! The open cover of a moving family by admissible times. -/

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

variable {d : Profile} {δ μ : ℝ} {Ω : ℂ → Set ℂ}

structure Inputs (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ) (S : Set ℂ) (δ : ℝ) : Prop where
  domain : IsOpen S
  based : ∀ p ∈ S, Based (F p) (Ω p)
  analytic : AnalyticOnNhd ℂ (uncurry F) (S ×ˢ ball 0 (1/2))
  angle : AnalyticOnNhd ℂ A S
  small : MapsTo A S (ball (0:ℂ) δ)
  sectorial : ∀ p ∈ S, sector (A p)

def Right (A : ℂ → ℂ) (S : Set ℂ) := ∀ p ∈ S, |(A p).im| ≤ (A p).re

def piece (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (N : ℕ) :=
  {p ∈ S | Fits C (A p) N}

theorem Inputs.piece_open (fp : Inputs F Ω A S δ) (C : ℝ) (N : ℕ) :
    IsOpen (piece A S C N) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hl,hr⟩
  have ht := Complex.continuous_re.continuousAt.comp ((fp.angle p hp).continuousAt.inv₀ (fp.sectorial p hp).1)
  have hb : ContinuousAt (fun q => (A q)⁻¹.re-C) p := ht.sub continuousAt_const
  filter_upwards [fp.domain.mem_nhds hp,(hb.sub continuousAt_const).eventually
    (gt_mem_nhds hl),hb.eventually (lt_mem_nhds hr)] with q hq h₁ h₂
  exact ⟨hq,h₁,h₂⟩

variable (bp : Program d l μ C δ) (fp : Inputs F Ω A S δ) (rp : Right A S)
include bp fp rp

theorem at_parameter (hp : p ∈ S) :
    32*d.R ≤ (A p)⁻¹.re ∧ μ ≤ (A p)⁻¹.re-C ∧ (∃ N, Fits d.C (A p) N) ∧
    ∀ N, Fits d.C (A p) N → (N:ℝ)+reserve d.R d.D ≤ (A p)⁻¹.re ∧
      ∀ s, Sign s → ∃ t φ, Produced d (F p) (Ω p) (A p) s l ((A p)⁻¹.re-C) N t φ :=
  bp.supply _ _ (fp.based _ hp) _ (fp.small hp) (fp.sectorial _ hp).1 (rp _ hp)

theorem moving_piece (N : ℕ) :
    MovingMark.Moving F A (piece A S d.C N) d.D₀ d.r₀ d.R₀ d.η d.ρ d.D d.R N :=
  ⟨bp.setup,fp.piece_open _ _,fp.angle.mono fun _ h => h.1,
    fp.analytic.mono fun _ h => ⟨h.1.1,h.2⟩,fun _ hp => (fp.based _ hp.1).base,
    fun _ hp => ball_subset_ball bp.small (fp.small hp.1),fun _ hp => fp.sectorial _ hp.1,
    fun _ hp => (at_parameter bp fp rp hp.1).1,
    fun _ hp => ((at_parameter bp fp rp hp.1).2.2.2 _ hp.2).1⟩

theorem at_piece (hp : p ∈ piece A S d.C N) (hs : Sign s) :
    ∃ t φ, Produced d (F p) (Ω p) (A p) s l ((A p)⁻¹.re-C) N t φ :=
  ((at_parameter bp fp rp hp.1).2.2.2 _ hp.2).2 s hs

end LeanLibrary.FamilyReturn
