module

public import LeanLibrary.ComplexDynamics.HolomorphicCollar.Inverse

/-! Joint analytic dependence of a normalization and its inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HolomorphicCollar

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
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

structure Normalizers (F : ℂ → ℂ → ℂ) (S : Set ℂ) : Prop where
  parameters : IsOpen S
  normal : ∀ p ∈ S, ParabolicReturn.Normalized (F p)
  analytic : AnalyticOnNhd ℂ (uncurry F) (S ×ˢ collar)

theorem from_samples (ho : IsOpen S) (hd : ∀ p ∈ S, ParabolicReturn.Normalized (F p))
    (hs : Sign s) (H : ℝ)
    (ht : ∀ w ∈ CubicLog.strip, H+1 < s.re*w.im → panel s .a w ∈ collar →
      AnalyticOnNhd ℂ (fun p => F p (panel s .a w)) S) :
    Normalizers F S :=
  ⟨ho,hd,joint_of_slices ho collar_open (fun p hp => (hd p hp).analytic)
    (evaluations ho hd hs H ht) (fun p hp => (hd p hp).injective)⟩

theorem Normalizers.inverse (d : Normalizers F S) (hp : p ∈ S) (hy : y ∈ F p '' collar) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => invFunOn (F q.1) collar q.2) (p,y) := by
  have hb : ∀ z ∈ collar, AnalyticOnNhd ℂ (fun p => F p z) S :=
    fun z hz p hp => (d.analytic (p,z) ⟨hp,hz⟩).comp (f := fun q => (q,z)) (analyticAt_id.prod analyticAt_const)
  have e := slice_sheet d.parameters collar_open (fun p hp => (d.normal p hp).analytic)
    hb (fun p hp => (d.normal p hp).injective)
  have he (q : ℂ) (hq : q ∈ S) : {z | q ∈ S ∧ z ∈ collar} = collar := by simp [hq]
  apply (inverse_analytic (p := p) (y := y) e (by rwa [he _ hp])).congr
  have ht : Tendsto Prod.fst (𝓝 (p,y)) (𝓝 p) := continuousAt_fst
  filter_upwards [ht.eventually (d.parameters.eventually_mem hp)] with q hq
  rw [he _ hq]

theorem Normalizers.on_image (d : Normalizers F S) (hp : p ∈ S) (hy : y ∈ F p '' collar) :
    AnalyticAt ℂ (uncurry fun p => restriction (F p)) (p,y) :=
  (model_deriv _).1.comp (d.inverse hp hy)

theorem Normalizers.common_disk (d : Normalizers F S) :
    AnalyticOnNhd ℂ (uncurry fun p => restriction (F p)) (S ×ˢ ball 0 (1/2)) :=
  fun _ hz => d.on_image hz.1 (image_mono ParabolicReturn.domain_sub
    ((d.normal _ hz.1).based.contains hz.2))

end LeanLibrary.HolomorphicCollar
