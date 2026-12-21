module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Operator

/-! Returning to the physical variables on open, moving, rotated images. -/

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

/-- The parameter belongs to S and the spatial point belongs to the rotated image. -/
def total (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (S V : Set ℂ) :=
  {q : ℂ × ℂ | q.1 ∈ S ∧ turn (A q.1)*q.2 ∈ F q.1 '' V}

theorem total_open (d : Normalizers F S) (ha : AnalyticOnNhd ℂ A S)
    (hv : IsOpen V) (hc : V ⊆ collar) : IsOpen (total F A S V) := by
  have hb : ∀ z ∈ V, AnalyticOnNhd ℂ (fun p => F p z) S :=
    fun z hz p hp => (d.analytic (p,z) ⟨hp,hc hz⟩).comp
      (f := fun q => (q,z)) (analyticAt_id.prod analyticAt_const)
  have e := slice_sheet d.parameters hv (fun p hp => (d.normal p hp).analytic.mono hc)
    hb (fun p hp => (d.normal p hp).injective.mono hc)
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p,z⟩ ⟨hp,hy⟩
  have ht : ContinuousAt (fun q : ℂ × ℂ => (q.1,turn (A q.1)*q.2)) (p,z) :=
    continuousAt_fst.prodMk (((turn_jet.1 _ (mem_univ _)).continuousAt.comp
      ((ha p hp).continuousAt.comp continuousAt_fst)).mul continuousAt_snd)
  have hy' : turn (A p)*z ∈ F p '' {x | p ∈ S ∧ x ∈ V} := by simpa [hp]
  filter_upwards [ht.tendsto.eventually (open_range e hy')] with q hq
  obtain ⟨x,⟨hq,hx⟩,he⟩ := hq
  exact ⟨hq,x,hx,he⟩

theorem on_total (d : Normalizers F S) (ha : AnalyticOnNhd ℂ A S)
    (he : ∀ p ∈ S, Extended (G p) (F p)) :
    AnalyticOnNhd ℂ (uncurry fun p => twist (G p) (turn (A p))) (total F A S collar) := by
  rintro ⟨p,z⟩ h
  have ht : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1,turn (A q.1)*q.2)) (p,z) :=
    analyticAt_fst.prod (((turn_jet.1 _ (mem_univ _)).comp
      ((ha p h.1).comp (f := Prod.fst) analyticAt_fst)).fun_mul analyticAt_snd)
  apply ((d.on_image h.1 h.2).comp (f := fun q : ℂ × ℂ => (q.1,turn (A q.1)*q.2)) ht).congr
  filter_upwards [(total_open d ha collar_open Subset.rfl).mem_nhds h] with q hq
  obtain ⟨hq,x,hx,hx'⟩ := hq
  change restriction (F q.1) (turn (A q.1)*q.2) = G q.1 (turn (A q.1)*q.2)
  rw [← hx',(d.normal _ hq).equation hx,(he _ hq).equation x hx]

theorem common_disk (d : Normalizers F S) (he : ∀ p ∈ S, Extended (G p) (F p)) :
    AnalyticOnNhd ℂ (uncurry G) (S ×ˢ ball 0 (1/2)) := by
  intro q hq
  apply (d.common_disk q hq).congr
  filter_upwards [(d.parameters.prod isOpen_ball).mem_nhds hq] with u hu
  obtain ⟨x,hx,hx'⟩ := (d.normal _ hu.1).based.contains hu.2
  change restriction (F u.1) u.2 = G u.1 u.2
  rw [← hx',(d.normal _ hu.1).equation (ParabolicReturn.domain_sub hx),
    (he _ hu.1).equation x (ParabolicReturn.domain_sub hx)]

end LeanLibrary.FamilyReturn
