module

public import LeanLibrary.ComplexDynamics.SignedOrbit.Angle

/-! The common collar and its normalizations are preserved by conjugation. -/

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

theorem mirror_source (S : Set ℂ) (a : ℂ) :
    reflectSet (source S a) = source (reflectSet S) (angleMirror a) := by
  ext z
  change turn a * conj z ∈ S ↔ conj (turn (angleMirror a) * z) ∈ S
  rw [← mirror_rotation,map_mul,starRingEnd_self_apply]

theorem mirror_image (φ : ℂ → ℂ) : reflectSet (φ '' domainV) = mirror φ '' domainV := by
  ext z
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨conj v,domain_invariant hv,by simp [mirror,he]⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨conj v,domain_invariant hv,by simp [mirror]⟩

theorem mirror_represents (h₀ : Represents h φ) : Represents (mirror h) (mirror φ) :=
  ⟨normalize_mirror h₀.normal domain_invariant (fun _ _ hd => reflected_derivative hd),
    normal_equation h₀.equation domain_invariant (fun z => (rational_conj z).2.1)⟩

theorem mirror_based (h₀ : Based h S) : Based (mirror h) (reflectSet S) := by
  rcases h₀ with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact Or.inl ⟨mirror_quadratic (fun z => (rational_conj z).2.2),rfl⟩
  exact Or.inr ⟨mirror φ,mirror_represents hφ,mirror_image φ⟩

theorem mirror_collar : MapsTo (fun z : ℂ => conj z) collar collar := by
  rintro z ⟨t,ht,rfl⟩
  exact ⟨conj t,by simpa only [mem_ball_zero_iff,norm_conj] using ht,(rational_conj t).1.symm⟩

theorem mirror_normal (d : ParabolicReturn.Normalized φ) :
    ParabolicReturn.Normalized (mirror φ) := by
  refine ⟨normalize_mirror d.toIsNormalizer domain_invariant
    (fun _ _ hd => reflected_derivative hd),DifferentiableOn.analyticOnNhd ?_ collar_open,?_⟩
  · intro z hz
    have hh := reflected_derivative (d.analytic _ (mirror_collar hz)).differentiableAt.hasDerivAt
    rw [starRingEnd_self_apply] at hh
    exact hh.differentiableAt.differentiableWithinAt
  intro z hz v hv he
  exact (starRingEnd ℂ).injective (d.injective (mirror_collar hz) (mirror_collar hv)
    ((starRingEnd ℂ).injective he))

structure Extended (h φ : ℂ → ℂ) : Prop where
  normal : ParabolicReturn.Normalized φ
  equation : ∀ z ∈ collar, h (φ z) = model z

theorem Extended.represents (d : Extended h φ) : Represents h φ :=
  ⟨d.normal.toIsNormalizer,fun z hz => d.equation z (ParabolicReturn.domain_sub hz)⟩

theorem Extended.reflected (d : Extended h φ) : Extended (mirror h) (mirror φ) := by
  refine ⟨mirror_normal d.normal,?_⟩
  intro z hz
  rw [mirror,mirror,starRingEnd_self_apply,d.equation _ (mirror_collar hz),
    (rational_conj _).2.1,starRingEnd_self_apply]

theorem Extended.analytic (d : Extended h φ) : AnalyticOnNhd ℂ h (φ '' collar) := by
  intro z hz
  refine (d.normal.return_analytic _ hz).congr ?_
  filter_upwards [d.normal.open_image.mem_nhds hz] with v hv
  obtain ⟨w,hw,rfl⟩ := hv
  exact (d.normal.equation hw).trans (d.equation _ hw).symm

end LeanLibrary.SignedOrbit
