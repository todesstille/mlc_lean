module

public import LeanLibrary.ComplexDynamics.CommonPetal.Prepare
public import LeanLibrary.ComplexDynamics.FamilyReturn.Result

/-! CommonPetal — Motion. -/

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

theorem shorten (hd : Transport h Z a t W U N J B ε) (hr : r ≤ B) :
    Transport h Z a t W U N J r ε := by
  have hh : band r ⊆ band B := fun _ hz => ⟨hz.1,hz.2.trans hr⟩
  exact ⟨hd.base,hd.model,hd.angle,hd.accuracy,hd.analytic.mono hh,
    fun _ hz => hd.inside _ (hh hz),fun _ hz => hd.image _ (hh hz),
    fun _ hz => hd.tracks _ (hh hz)⟩

structure Motion (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ) (S : Set ℂ)
    (s : ℂ) (l : ℕ) (C B : ℝ) (Y G : ℂ → ℂ → ℂ) : Prop where
  normal : Normalizers G S
  angle : AnalyticOnNhd ℂ (fun p => LocatedReturn.angle (F p) (A p) s) S
  width : ∀ p ∈ S, B ≤ (A p)⁻¹.re-C+1
  panel : ∀ p ∈ S, Panel (F p) (Ω p) (A p) s l ((A p)⁻¹.re-C) (Y p) (G p)
  slice : ∀ w ∈ band B, AnalyticOnNhd ℂ (fun p => Y p w) S

theorem Scheme.motion (b : Scheme d l μ C δ) (fp : Inputs F Ω A S δ)
    (rp : Right A S) (hs : Sign s) (hN : ∀ p ∈ S, Fits d.C (A p) N)
    (hB : ∀ p ∈ S, B ≤ (A p)⁻¹.re-C+1) :
    ∃ Y G, Motion F Ω A S s l C B Y G := by
  have hb : PetalMotion.Base F S := ⟨fp.domain,fun _ hp => (fp.based _ hp).base,fp.analytic⟩
  choose! L hL using fun p (hp : p ∈ S) => PetalMotion.labels (hb.base p hp)
  have he (p) (hp : p ∈ S) :=
    ((b.supply _ _ (fp.based p hp) _ (fp.small hp) (fp.sectorial p hp).1
      (rp p hp)).2.2.2 N (hN p hp)).2 (L p) (hL p hp) s hs
  choose! t Y G ht using he
  have ht' : ∀ p ∈ S, Mark (F p) (A p) (coordinates F A d.R N p) N d.J (t p) :=
    fun p hp => (ht p hp).produced.1
  have hm := moving_piece b.program fp rp N
  rw [show FamilyReturn.piece A S d.C N = S from
    Set.ext fun p => ⟨fun h => h.1,fun hp => ⟨hp,hN p hp⟩⟩] at hm
  obtain ⟨hg,ha⟩ := selection (G := G) b.program fp rp hs fun p hp =>
    ⟨N,t p,hN p hp,(ht p hp).produced⟩
  exact ⟨Y,G,hg,ha,hB,fun _ hp => (ht _ hp).panel,
    fun _ hw => PetalMotion.moving_transport (E := Y) hb hL hm ht'
      (fun p hp => shorten (ht p hp).transport (hB p hp)) hw⟩

end LeanLibrary.CommonPetal
