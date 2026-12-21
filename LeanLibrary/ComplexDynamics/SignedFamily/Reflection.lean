module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Result

/-! Reflection of holomorphic families, with conjugation also in parameter space. -/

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

def reflected (F : ℂ → ℂ → ℂ) (p : ℂ) := mirror (F (conj p))

def reflectedDomain (Ω : ℂ → Set ℂ) (p : ℂ) := reflectSet (Ω (conj p))

def reflectedAngle (A : ℂ → ℂ) (p : ℂ) := angleMirror (A (conj p))

theorem open_reflect (hS : IsOpen S) : IsOpen (reflectSet S) :=
  hS.preimage continuous_conj

theorem reflected_analytic (ha : AnalyticOnNhd ℂ A S) :
    AnalyticOnNhd ℂ (reflectedAngle A) (reflectSet S) := by
  intro p hp
  have hh := (ha (conj p) hp).star_star.neg
  change AnalyticAt ℂ (reflectedAngle A) (conj (conj p)) at hh
  simpa only [starRingEnd_self_apply] using hh

theorem reflected_joint (ha : AnalyticOnNhd ℂ (uncurry F) (S ×ˢ V))
    (hv : MapsTo (fun z : ℂ => conj z) V V) :
    AnalyticOnNhd ℂ (uncurry (reflected F)) (reflectSet S ×ˢ V) := by
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  have hh := (ha (conj p,conj z) ⟨hp,hv hz⟩).star_star
  change AnalyticAt ℂ (uncurry (reflected F)) (conj (conj p),conj (conj z)) at hh
  simpa only [starRingEnd_self_apply] using hh

theorem reflect_input (fp : Inputs F Ω A S δ) :
    Inputs (reflected F) (reflectedDomain Ω) (reflectedAngle A) (reflectSet S) δ := by
  refine ⟨open_reflect fp.domain,fun p hp => mirror_based (fp.based (conj p) hp),
    reflected_joint fp.analytic ?_,reflected_analytic fp.angle,?_,?_⟩
  · intro z hz
    simpa [mem_ball_zero_iff] using hz
  · intro p hp
    simpa [reflectedAngle,angleMirror,mem_ball_zero_iff] using fp.small (x := conj p) hp
  intro p hp
  simpa [LiftSeam.sector,reflectedAngle,angleMirror] using fp.sectorial (conj p) hp

theorem reflect_normalizers (d : Normalizers Φ S) :
    Normalizers (reflected Φ) (reflectSet S) :=
  ⟨open_reflect d.parameters,fun p hp => mirror_normal (d.normal (conj p) hp),
    reflected_joint d.analytic mirror_collar⟩

end LeanLibrary.SignedFamily
