module

public import LeanLibrary.ComplexDynamics.SignedFamily.Local

/-! The negative sector in the double-reflection convention. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedFamily

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.HolomorphicCollar
open LeanLibrary.FamilyReturn LeanLibrary.SectorReflection
open LeanLibrary.ReflectedLift
open scoped ComplexConjugate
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
variable {δ μ : ℝ} {Ω : ℂ → Set ℂ} {Φ : ℂ → ℂ → ℂ}
variable {op : Operator}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

def opposite (op : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) :=
  op (mirror h) (reflectSet V) (angleMirror a) s

def Left (A : ℂ → ℂ) (S : Set ℂ) := ∀ p ∈ S, |(A p).im| ≤ -(A p).re

theorem reflected_right (hl : Left A S) : Right (reflectedAngle A) (reflectSet S) := by
  intro p hp
  simpa [reflectedAngle,angleMirror] using hl (conj p) hp

theorem left_returns (d : RightOperator op l μ C δ) (fp : Inputs F Ω A S δ)
    (hl : Left A S) (hw : ∀ p ∈ S, turn (A p) ∈ FixedPointSplitting.window)
    (hs : Sign s) :
    let Ψ := fun p => opposite op (F p) (Ω p) (A p) s
    Returns F Ω A S (fun p => mirror (restriction (Ψ p))) (fun p => mirror (Ψ p))
      (fun p => -angle (F p) (A p) s) l μ C := by
  intro Ψ
  have hr := reflect_input fp
  have e := reflect_returns hr (d.returns hr (reflected_right hl) hs)
  have hh : reflected (reflected F) = F := by funext p;simp [reflected,mirror_twice]
  have hv : reflectedDomain (reflectedDomain Ω) = Ω := by
    funext p;simp [reflectedDomain,mirror_set_twice]
  have ha : reflectedAngle (reflectedAngle A) = A := by
    funext p;simp [reflectedAngle,mirror_twice_angle]
  rw [hh,hv,ha,mirror_set_twice] at e
  apply patch e
  · intro p _
    simp [reflected,reflectedDomain,reflectedAngle,Ψ,opposite]
  · intro p _
    simp [reflected,reflectedDomain,reflectedAngle,Ψ,opposite]
  intro p hp
  simp only [reflected,reflectedAngle,starRingEnd_self_apply,
    mirror_angle (fp.based _ hp).base (hw p hp)]
  simp [angleMirror]

def coordinate (op : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) :=
  if 0 < a.re then op h V a s else mirror (opposite op h V a s)

def base (op : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) :=
  if 0 < a.re then restriction (op h V a s) else mirror (restriction (opposite op h V a s))

end LeanLibrary.SignedFamily
