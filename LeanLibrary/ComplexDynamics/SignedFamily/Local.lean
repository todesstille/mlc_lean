module

public import LeanLibrary.ComplexDynamics.SignedFamily.Reflection

/-! Reflection and localization of full holomorphic returns. -/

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

variable {β : ℂ → ℂ}

theorem reflect_returns (fp : Inputs F Ω A S δ) (e : Returns F Ω A S G Φ β l μ C) :
    Returns (reflected F) (reflectedDomain Ω) (reflectedAngle A) (reflectSet S)
      (reflected G) (reflected Φ) (reflectedAngle β) l μ C := by
  refine ⟨reflect_normalizers e.normal,reflected_analytic e.angle,
    fun p hp => (e.extends_on (conj p) hp).reflected,?_,?_⟩
  · intro p hp
    rw [reflectedAngle,mirror_reciprocal,abs_neg]
    exact e.width _ hp
  intro p hp
  obtain ⟨Z,hZ⟩ := e.lifts (conj p) hp
  have db : Based (G (conj p)) (Φ (conj p) '' domainV) :=
    Or.inr ⟨Φ (conj p),(e.extends_on _ hp).represents,rfl⟩
  have hr := hZ.reflect (twist_analytic (fp.based _ hp) _) (twist_analytic db _)
  rw [reflected_map,reflected_map,mirror_source,mirror_source,mirror_image] at hr
  rw [reflectedAngle,mirror_reciprocal,abs_neg]
  exact ⟨_,hr⟩

theorem restrict_input (fp : Inputs F Ω A S δ) (ho : IsOpen V) (hv : V ⊆ S) :
    Inputs F Ω A V δ :=
  ⟨ho,fun p hp => fp.based p (hv hp),fp.analytic.mono fun _ h => ⟨hv h.1,h.2⟩,
    fp.angle.mono hv,fun _ hp => fp.small (hv hp),fun p hp => fp.sectorial p (hv hp)⟩

theorem patch {G' Φ' : ℂ → ℂ → ℂ} {β' : ℂ → ℂ}
    (e : Returns F Ω A S G Φ β l μ C)
    (hg : EqOn G G' S) (hφ : EqOn Φ Φ' S) (hb : EqOn β β' S) :
    Returns F Ω A S G' Φ' β' l μ C := by
  have ho := e.normal.parameters
  refine ⟨⟨ho,fun p hp => (hφ hp) ▸ e.normal.normal p hp,?_⟩,?_,?_,e.width,?_⟩
  · intro q hq
    apply (e.normal.analytic q hq).congr
    have ht : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuousAt_fst
    filter_upwards [ht.eventually (ho.eventually_mem hq.1)] with u hu
    exact congrFun (hφ hu) u.2
  · intro p hp
    exact (e.angle p hp).congr ((ho.eventually_mem hp).mono fun _ hq => hb hq)
  · intro p hp
    rw [← hg hp,← hφ hp]
    exact e.extends_on p hp
  intro p hp
  rw [← hg hp,← hφ hp,← hb hp]
  exact e.lifts p hp

theorem glue (ho : IsOpen S)
    (he : ∀ p ∈ S, ∃ U, p ∈ U ∧ Returns F Ω A U G Φ β l μ C) :
    Returns F Ω A S G Φ β l μ C := by
  refine ⟨⟨ho,?_,?_⟩,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,h,e⟩ := he p hp
    exact e.normal.normal _ h
  · rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain ⟨_,h,e⟩ := he p hp
    exact e.normal.analytic (p,z) ⟨h,hz⟩
  · intro p hp
    obtain ⟨_,h,e⟩ := he p hp
    exact e.angle _ h
  · intro p hp
    obtain ⟨_,h,e⟩ := he p hp
    exact e.extends_on _ h
  · intro p hp
    obtain ⟨_,h,e⟩ := he p hp
    exact e.width _ h
  intro p hp
  obtain ⟨_,h,e⟩ := he p hp
  exact e.lifts _ h

end LeanLibrary.SignedFamily
