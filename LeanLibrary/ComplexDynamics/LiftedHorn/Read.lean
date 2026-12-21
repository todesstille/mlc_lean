module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Walk

/-! LiftedHorn — Read. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftedHorn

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

open LeanLibrary.CommonPetal

open LeanLibrary.LiftedFamily LeanLibrary.HyperbolicComponents
variable {η₁ : ℂ}

/-- A reading can use any positive entry time, including different
times on the two charts. The first l steps of remaining room are kept. -/
def reads (a : ℂ) (U : ℂ → ℂ) (B : ℝ) (l : ℕ) (x z : ℂ) :=
  ∃ k : ℕ, 1 ≤ (z+k).re ∧ (z+k).re+l ≤ B+1 ∧
    (quadraticMap (param a))^[k] x = physicalPoint a U (z+k)

theorem turn_shift (z : ℂ) (k : ℕ) : turn (z+k) = turn z := by
  rw [← upper,← upper z,cylinder_eq (show Sign 1 from Or.inl rfl)]
  exact Or.inr ⟨k,by rw [add_sub_cancel_right]⟩


theorem compare_read (hp : Panel Qzero V a 1 l B U φ)
    (hx : reads a U B l x z) (hy : reads a U B l y w)
    (hv : turn z ∈ domain φ (turn (-a⁻¹)))
    (he : project φ (turn (-a⁻¹)) (turn z) = turn w) :
    ∃ i j : ℕ, B-1 < z.re+i-(w.re+j) ∧ z.re+i-(w.re+j) ≤ B+l ∧
      (quadraticMap (param a))^[i] x = (quadraticMap (param a))^[j] y := by
  obtain ⟨i,h₁,h₂,hu⟩ := hx
  obtain ⟨j,h₃,h₄,hw⟩ := hy
  obtain ⟨m,n,hm,hn,hh⟩ := linked hp h₁ h₂ (by rwa [turn_shift])
    (show w+j ∈ band (B+1) from ⟨h₃,by linarith [Nat.cast_nonneg (α := ℝ) l]⟩)
    (by rwa [turn_shift,turn_shift])
  rw [add_re,add_re,natCast_re,natCast_re] at hm hn
  exact ⟨m+i,n+j,by push_cast;linarith,by push_cast;linarith,
    by rwa [iterate_add_apply,iterate_add_apply _ n j,hu,hw]⟩

theorem short_delay (hp : Panel Qzero V a 1 l B U φ)
    (hx : reads a U B l x z) (hy : reads a U B l y w)
    (hv : turn z ∈ domain φ (turn (-a⁻¹)))
    (he : project φ (turn (-a⁻¹)) (turn z) = turn w)
    (h₁ : z.re - w.re ≤ B-1) (h₂ : B+l < 2*(N:ℝ) + z.re - w.re) :
    ∃ i j : ℕ, i < j+N ∧ j < i+N ∧
      (quadraticMap (param a))^[N+i] x = (quadraticMap (param a))^[j] y := by
  obtain ⟨i,j,hi,hj,hh⟩ := compare_read hp hx hy hv he
  have ha : i < j+N+N := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast; linarith
  have hb : j < i := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith
  refine ⟨i,N+j,by omega,by omega,?_⟩
  rw [iterate_add_apply,iterate_add_apply _ N j,hh]

end LeanLibrary.LiftedHorn
