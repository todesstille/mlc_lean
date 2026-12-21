module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Flight

/-! LiftedHorn — Walk. -/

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

theorem walk (hp : Panel Qzero V a 1 l B U φ) (hz : z ∈ band (B+1))
    (hb : z.re+n ≤ B+1) :
    (quadraticMap (param a))^[n] (physicalPoint a U z) = physicalPoint a U (z+n) := by
  refine (((affine_conjugacy a).iterate_right n) (U z)).symm.trans ?_
  rw [PerturbedAtlas.iterate hp.clear.toNormalized hz hb]
  rfl

theorem same (hp : Panel Qzero V a 1 l B U φ) (hz : z ∈ band (B+1))
    (hw : w ∈ band (B+1)) (he : turn z = turn w) :
    ∃ i j : ℕ, z.re+i = w.re+j ∧
      (quadraticMap (param a))^[i] (physicalPoint a U z) =
      (quadraticMap (param a))^[j] (physicalPoint a U w) := by
  rw [← upper z,← upper w,cylinder_eq (show Sign 1 from Or.inl rfl)] at he
  rcases he with ⟨i,hi⟩|⟨j,hj⟩
  · have hh : z+i = w := by rw [hi,sub_add_cancel]
    have hr := congrArg Complex.re hh
    rw [add_re,natCast_re] at hr
    exact ⟨i,0,by simpa using hr,by rw [walk hp hz (hr.trans_le hw.2),hh,iterate_zero_apply]⟩
  · have hh : w+j = z := by rw [hj,sub_add_cancel]
    have hr := congrArg Complex.re hh
    rw [add_re,natCast_re] at hr
    exact ⟨0,j,by simpa using hr.symm,by rw [walk hp hw (hr.trans_le hz.2),hh,iterate_zero_apply]⟩

/-- Normalized time is independent of the strip representative, up to
the same absolute flight budget. -/
theorem linked (hp : Panel Qzero V a 1 l B U φ)
    (hz : 1 ≤ z.re) (hb : z.re + l ≤ B+1)
    (hx : turn z ∈ domain φ (turn (-a⁻¹)))
    (hw : w ∈ band (B+1))
    (he : project φ (turn (-a⁻¹)) (turn z) = turn w) :
    ∃ i j : ℕ, B-1 < z.re+i-(w.re+j) ∧ z.re+i-(w.re+j) ≤ B+l ∧
      (quadraticMap (param a))^[i] (physicalPoint a U z) =
      (quadraticMap (param a))^[j] (physicalPoint a U w) := by
  obtain ⟨v,m,h₁,h₂,h₃,h₄,h₅,h₆⟩ := flight hp hz hb hx
  obtain ⟨i,j,hi,hh⟩ := same hp (show v ∈ band (B+1) from
    ⟨h₁,by linarith [hp.clear.room]⟩) hw (h₅.symm.trans he)
  exact ⟨i+m,j,by push_cast;linarith,by push_cast;linarith,by rwa [iterate_add_apply,h₆]⟩

end LeanLibrary.LiftedHorn
