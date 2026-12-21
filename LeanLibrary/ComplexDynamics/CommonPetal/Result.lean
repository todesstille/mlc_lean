module

public import LeanLibrary.ComplexDynamics.CommonPetal.Motion
public import LeanLibrary.ComplexDynamics.FamilyReturn.Result

/-! CommonPetal — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CommonPetal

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

/-- The same construction provides the holomorphic physical inverse
*and* the projected return, coupled on every panel, including the tails.
The reciprocal real parts may vary on any fixed open interval of length one. -/
theorem common_motion :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, ∃ δ > 0, ∃ L : ℝ,
      ∀ {F Ω A S s B T}, Inputs F Ω A S δ → Right A S → Sign s →
        L ≤ T → (∀ p ∈ S, |(A p)⁻¹.re-T| < 1/2) →
        B ≤ T-C+1/2 →
        ∃ Y G, μ ≤ T-C ∧ Motion F Ω A S s l C B Y G := by
  obtain ⟨C,hC,h⟩ := schemes
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl μ
  obtain ⟨δ,hδ,d,b⟩ := hl μ
  refine ⟨δ,hδ,max (d.C+2) (μ+C),?_⟩
  intro F Ω A S s B T fp rp hs hT hb hB
  obtain ⟨ht,ht'⟩ := max_le_iff.mp hT
  let N := ⌊T-d.C-1/2⌋₊
  have hn : ∀ p ∈ S, Fits d.C (A p) N := by
    intro p hp
    obtain ⟨hl,hr⟩ := abs_lt.mp (hb p hp)
    unfold Fits N
    constructor
    · linarith [Nat.lt_floor_add_one (T-d.C-1/2)]
    · linarith [Nat.floor_le (show 0 ≤ T-d.C-1/2 by linarith)]
  obtain ⟨Y,G,hg⟩ := b.motion fp rp hs hn (B := B) (fun p hp => by
    linarith [(abs_lt.mp (hb p hp)).1])
  exact ⟨Y,G,by linarith,hg⟩

end LeanLibrary.CommonPetal
