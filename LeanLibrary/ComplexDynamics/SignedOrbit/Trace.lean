module

public import LeanLibrary.ComplexDynamics.CylinderOrbit.Result
public import LeanLibrary.ComplexDynamics.ReflectedLift.Result

/-! A physical lifting property stable under reflection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOrbit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CylinderOrbit LeanLibrary.ReflectedLift LeanLibrary.SectorReflection
open scoped ComplexConjugate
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

variable {F π₀ : ℂ → ℂ} {τ : ℕ → ℕ} {i : ℕ} {A : ℝ} {φ : ℂ → ℂ}

/-- A trace records every intermediate marked time, even when a period is
a multiple of the least period. -/
structure Trace (f : ℂ → ℂ) (V : Set ℂ) (F π₀ : ℂ → ℂ) (A : ℝ) (l : ℕ)
    (a x : ℂ) (n : ℕ) (τ : ℕ → ℕ) : Prop where
  start : τ 0 = 0
  marks : ∀ i ≤ n, π₀ (f^[τ i] a) = F^[i] x
  clock : ∀ i < n, τ i < τ (i+1) ∧ A-1 < (τ (i+1):ℝ)-τ i ∧ (τ (i+1):ℝ)-τ i ≤ A-2+l
  path : Segment f (V \ {0}) a (τ n)
  germ : ∀ i ≤ n, ∀ᶠ z in 𝓝 a, F^[i] (π₀ z) = π₀ (f^[τ i] z)

structure Lifts (f : ℂ → ℂ) (V : Set ℂ) (F : ℂ → ℂ) (S : Set ℂ)
    (π₀ : ℂ → ℂ) (A : ℝ) (l : ℕ) : Prop where
  finite : ∀ n : ℕ, (∀ i < n, F^[i] criticalValue ∈ S \ {0}) →
    ∃ τ, Trace f V F π₀ A l criticalValue criticalValue n τ
  periodic : ∀ x n, Returns F S x n → ∃ a τ, Trace f V F π₀ A l a x n τ ∧
    0 < τ n ∧ f^[τ n] a = a ∧ deriv (f^[τ n]) a = deriv (F^[n]) x

theorem of_walk {p : PetalData f V} (h : Walk p s F l a x n τ) :
    Trace f V F (read p s) p.width l a x n τ :=
  ⟨h.start,fun _ hi => (h.marks _ hi).2,fun _ hi => h.increment hi,
    (h.trace le_rfl).1,fun _ hi => (h.trace hi).2⟩

theorem of_output {p : PetalData f V} (d : Output p s b l φ) :
    Lifts f V (renorm φ b) (CylinderOrbit.domain φ b) (read p s) p.width l := by
  constructor
  · intro n hn
    obtain ⟨t,ht⟩ := d.finite hn
    exact ⟨t,of_walk ht⟩
  intro x n hr
  obtain ⟨a,t,ht⟩ := d.cycle hr
  exact ⟨a,t,of_walk ht.toWalk,ht.positive,ht.closed,ht.multiplier⟩

end LeanLibrary.SignedOrbit
