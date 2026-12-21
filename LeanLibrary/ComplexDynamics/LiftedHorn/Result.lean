module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Disk

/-! LiftedHorn — Result. -/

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

def openStrip (B : ℝ) := {w : ℂ | 1 < w.re ∧ w.re < B}

theorem strip_open (B : ℝ) : IsOpen (openStrip B) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem section_inj (hp : Panel Qzero V a 1 l B U φ) :
    InjOn (physicalPoint a U) (band (B+1)) := by
  intro z hz w hw h
  simp only [physicalPoint,comp_apply,LiftedFamily.affine] at h
  exact hp.clear.univalent hz hw (mul_left_cancel₀ (scale_ne a) (add_right_cancel h))

theorem physical_sheet {Y : ℂ → ℂ → ℂ}
    (hm : Motion (fun _ => Qzero) Ω A S 1 l C B Y G) (ha : AnalyticOnNhd ℂ A S) :
    Sheet (fun p => physicalPoint (A p) (Y p))
      (fun p => {z | p ∈ S ∧ z ∈ openStrip B}) := by
  have hh (p) (hp : p ∈ S) : openStrip B ⊆ band ((A p)⁻¹.re-C+1) :=
    fun z hz => ⟨hz.1.le,hz.2.le.trans (hm.width p hp)⟩
  apply slice_sheet hm.normal.parameters (strip_open B)
  · intro p hp z hz
    exact (analyticAt_const.fun_mul ((hm.panel p hp).clear.analytic _ (hh p hp hz))).fun_add
      analyticAt_const
  · intro z hz p hp
    have hc : AnalyticAt ℂ (fun q => turn (A q)) p :=
      (analyticAt_const.fun_mul (ha _ hp)).cexp
    exact ((analyticAt_const.fun_mul (hc.pow 2)).fun_mul
      (hm.slice z ⟨hz.1.le,hz.2.le⟩ p hp)).fun_add (hc.div_const)
  · exact fun p hp => (section_inj (hm.panel p hp)).mono (hh p hp)

end LeanLibrary.LiftedHorn
