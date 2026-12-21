module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Physical

/-! Right-sector family theorem, including physical lifts on both cylinder ends. -/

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

variable {δ μ : ℝ} {Ω : ℂ → Set ℂ} {Φ : ℂ → ℂ → ℂ}

/-- The output map and the univalent coordinate are tracked separately.
The angle B is the actual input rotation of the new base map. -/
structure Returns (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ)
    (S : Set ℂ) (G Φ : ℂ → ℂ → ℂ) (B : ℂ → ℂ) (l : ℕ) (μ C : ℝ) : Prop where
  normal : Normalizers Φ S
  angle : AnalyticOnNhd ℂ B S
  extends_on : ∀ p ∈ S, Extended (G p) (Φ p)
  width : ∀ p ∈ S, μ ≤ |(A p)⁻¹.re|-C
  lifts : ∀ p ∈ S, ∃ Z, Lifts (twist (F p) (turn (A p))) (source (Ω p) (A p))
    (twist (G p) (turn (B p))) (source (Φ p '' domainV) (B p)) Z (|(A p)⁻¹.re|-C) l

variable {B' : ℂ → ℂ}

theorem Returns.physical (e : Returns F Ω A S G Φ B' l μ C) :
    IsOpen (total Φ B' S domainV) ∧ IsOpen (total Φ B' S collar) ∧
    AnalyticOnNhd ℂ (uncurry fun p => twist (G p) (turn (B' p))) (total Φ B' S collar) :=
  ⟨total_open e.normal e.angle InouShishikuraDomain.domain_open ParabolicReturn.domain_sub,
    total_open e.normal e.angle collar_open Subset.rfl,on_total e.normal e.angle e.extends_on⟩

theorem Returns.iterate (e : Returns F Ω A S G Φ B' l μ C)
    (hδ : MapsTo B' S (ball (0:ℂ) δ)) (hs : ∀ p ∈ S, sector (B' p)) :
    Inputs G (fun p => Φ p '' domainV) B' S δ :=
  ⟨e.normal.parameters,fun p hp => Or.inr ⟨Φ p,(e.extends_on _ hp).represents,rfl⟩,
    common_disk e.normal e.extends_on,e.angle,hδ,hs⟩

theorem RightOperator.returns {R : Operator} (op : RightOperator R l μ C δ)
    (fp : Inputs F Ω A S δ) (rp : Right A S) (hs : Sign s) :
    let Φ := fun p => R (F p) (Ω p) (A p) s
    Returns F Ω A S (fun p => restriction (Φ p)) Φ
      (fun p => -angle (F p) (A p) s) l μ C := by
  intro Φ
  obtain ⟨hφ,hb⟩ := op.holomorphic fp rp s hs
  have act (p) (hp : p ∈ S) : μ ≤ |(A p)⁻¹.re|-C ∧
      Active (F p) (Ω p) (A p) s l (|(A p)⁻¹.re|-C) (Φ p) := by
    have hr := rp p hp
    rw [abs_of_nonneg (show 0 ≤ (A p)⁻¹.re by
      rw [inv_re];exact div_nonneg ((abs_nonneg _).trans hr) (normSq_nonneg _))]
    exact op.active _ _ (fp.based _ hp) _ (fp.small hp) (fp.sectorial _ hp).1 hr _ hs
  exact ⟨hφ,fun p hp => (hb p hp).neg,
    fun p hp => ⟨hφ.normal p hp,fun _ hz => (hφ.normal p hp).equation hz⟩,
    fun p hp => (act p hp).1,fun p hp => (act p hp).2.paths⟩

theorem right_operators :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, ∃ δ > 0, ∃ R, RightOperator R l μ C δ := by
  obtain ⟨C,hC,h⟩ := programs
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro μ
  obtain ⟨δ,hδ,d,bp⟩ := hl μ
  exact ⟨δ,hδ,operator_of_program bp⟩

end LeanLibrary.FamilyReturn
