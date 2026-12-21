module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Cover

/-! Holomorphic selection across all changes of the auxiliary time. -/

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
variable (bp : Program d l μ C δ) (fp : Inputs F Ω A S δ) (rp : Right A S)
include bp fp rp

theorem sample_on_piece (hs : Sign s) (hw : w ∈ CubicLog.strip)
    (hh : d.H+1 < s.re*w.im) (hc : panel s .a w ∈ collar)
    (hG : ∀ q ∈ S, ∃ i t, Fits d.C (A q) i ∧
      Produced d (F q) (Ω q) (A q) s l ((A q)⁻¹.re-C) i t (G q)) (N : ℕ) :
    AnalyticOnNhd ℂ (fun q => G q (panel s .a w)) (piece A S d.C N) := by
  have hm := moving_piece bp fp rp N
  choose! v φ hv using fun q (hq : q ∈ piece A S d.C N) => at_piece bp fp rp hq hs
  have ht : ∀ q ∈ piece A S d.C N,
      Mark (F q) (A q) (coordinates F A d.R N q) N d.J (v q) :=
    fun q hq => (hv q hq).1
  apply analytic_sample hm (s := s) (n := d.n) (w := w) ht
  intro q hq
  obtain ⟨i,t,hi,hmark,_,hsamp⟩ := hG q hq.1
  obtain ⟨z,hz,_⟩ := (hv q hq).2.2 _ hw hh hc
  have hl := ((at_parameter bp fp rp hq.1).2.2.2 i hi).1
  exact ⟨z,hz,sample_eq (MovingFlight.passage hm hq) hl (hm.length q hq)
    hmark (ht q hq) hsamp hw hh hc hz⟩

theorem selection (hs : Sign s)
    (hG : ∀ q ∈ S, ∃ i t, Fits d.C (A q) i ∧
      Produced d (F q) (Ω q) (A q) s l ((A q)⁻¹.re-C) i t (G q)) :
    Normalizers G S ∧ AnalyticOnNhd ℂ (fun p => angle (F p) (A p) s) S := by
  have act (p) (hp : p ∈ S) : Active (F p) (Ω p) (A p) s l ((A p)⁻¹.re-C) (G p) := by
    obtain ⟨_,_,_,_,h,_⟩ := hG p hp
    exact h
  refine ⟨from_samples fp.domain (fun p hp => (act p hp).normal) hs d.H ?_,?_⟩
  · intro w hw hh hc p hp
    obtain ⟨i,hi⟩ := (at_parameter bp fp rp hp).2.2.1
    exact sample_on_piece bp fp rp hs hw hh hc hG i p ⟨hp,hi⟩
  intro p hp
  obtain ⟨i,hi⟩ := (at_parameter bp fp rp hp).2.2.1
  exact moving_angle (moving_piece bp fp rp i) s p ⟨hp,hi⟩

end LeanLibrary.FamilyReturn
