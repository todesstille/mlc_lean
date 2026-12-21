module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Model

/-! LiftedHorn — Flight. -/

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

/-- Starting at a prescribed real position in the strip gives a
uniform additive time error, including for very high imaginary parts. -/
theorem flight (hp : Panel Qzero V a 1 l B U φ)
    (hz : 1 ≤ z.re) (hb : z.re + l ≤ B+1)
    (hx : turn z ∈ domain φ (turn (-a⁻¹))) :
    ∃ (w : ℂ) (j : ℕ), 1 ≤ w.re ∧ w.re ≤ 2 ∧
      B+1 < z.re+j ∧ z.re+j+2 ≤ B+1+l ∧
      project φ (turn (-a⁻¹)) (turn z) = turn w ∧
      (quadraticMap (param a))^[j] (physicalPoint a U z) = physicalPoint a U w := by
  obtain ⟨E,hF,hφ⟩ := hp.atlas
  rw [LocatedReturn.angle,ite_eq_left_iff.mpr (by simp)] at hφ
  obtain ⟨i,w,hw,_,hE,he,hg,ht⟩ :=
    hF.resolve hφ (x := criticalValue * turn z) hx (mul_ne_zero cv_ne (Complex.exp_ne_zero _))
  have hd := (CylinderGerm.before_after hF hw).2
  rw [upper] at hg
  rw [← upper z] at he
  have ha := (cylinder_eq (show Sign 1 from Or.inl rfl)).mp (mul_left_cancel₀ cv_ne he)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, E i w = z+j := by
    rcases ha with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨j,by rw [hj,sub_add_cancel]⟩
    · rw [hj,sub_re,natCast_re] at hd
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc := hE.2
  rw [hj,add_re,natCast_re] at hd hc
  refine ⟨w,l+j,hw.1.1,hw.1.2,by push_cast;linarith,by push_cast;linarith,?_,?_⟩
  · rw [project,show restriction φ (turn (-a⁻¹) * (criticalValue * turn z)) =
        twist (restriction φ) (turn (-a⁻¹)) (criticalValue * turn z) from rfl,
      hg,mul_div_cancel_left₀ _ cv_ne]
  · have hh := ht.endpoint
    rw [hj,← PerturbedAtlas.iterate hp.clear.toNormalized
      (show z ∈ band (B+1) from ⟨hz,by linarith [Nat.cast_nonneg (α := ℝ) l]⟩)
      (by linarith : z.re + j ≤ B+1),← iterate_add_apply] at hh
    exact (((affine_conjugacy a).iterate_right (l+j)) (U z)).symm.trans (congrArg (affine a) hh)

end LeanLibrary.LiftedHorn
