module

public import LeanLibrary.ComplexDynamics.SignedOrbit.Trace

/-! Reflect the entire marked trace, including all germ identities. -/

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

theorem Trace.reflect (d : Trace f V F π₀ A l a x n τ) :
    Trace (mirror f) (reflectSet V) (mirror F) (mirror π₀) A l (conj a) (conj x) n τ := by
  refine ⟨d.start,?_,d.clock,mirror_segment d.path (fun i => orbit_conj f i a)
    (fun _ => reflect_domain),?_⟩
  · intro j hj
    rw [orbit_conj,orbit_conj,mirror,starRingEnd_self_apply,d.marks j hj]
  intro j hj
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 (conj a)) (𝓝 a) := by
    simpa using (continuous_star.continuousAt (x := conj a) :
      ContinuousAt (fun z : ℂ => conj z) (conj a)).tendsto
  filter_upwards [hc.eventually (d.germ j hj)] with z hz
  simp only [mirror_iterate,mirror,starRingEnd_self_apply,hz]

theorem Lifts.reflect (d : Lifts f V F S π₀ A l) (hf : AnalyticOnNhd ℂ f V)
    (hF : AnalyticOnNhd ℂ F S) :
    Lifts (mirror f) (reflectSet V) (mirror F) (reflectSet S) (mirror π₀) A l := by
  constructor
  · intro m ho
    have hh := positive_orbit ho (mirror_iterate F) (fun _ => reflect_domain)
    rw [value_real] at hh
    obtain ⟨t,ht⟩ := d.finite _ hh
    exact ⟨t,by simpa only [value_real] using ht.reflect⟩
  intro x n hr
  have ho := positive_orbit hr.orbit (mirror_iterate F) (fun _ => reflect_domain)
  have hc := positive_return hr ho (mirror_iterate F n)
  obtain ⟨a,t,hp,ht,he,hd⟩ := d.periodic _ _ hc
  have ha := segment_analytic hf (a := a) (n := t n) (fun i hi => (hp.path i hi).1)
  have hx := segment_analytic hF (return_segment hc)
  refine ⟨conj a,t,by simpa using hp.reflect,ht,by rw [orbit_conj,he],?_⟩
  rw [iterate_multiplier ha (mirror_iterate f (t n)),hd]
  simpa using (iterate_multiplier hx (mirror_iterate F n)).symm

end LeanLibrary.SignedOrbit
