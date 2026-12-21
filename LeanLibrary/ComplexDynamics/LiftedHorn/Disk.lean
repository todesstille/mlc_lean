module

public import LeanLibrary.ComplexDynamics.LiftedHorn.Read

/-! LiftedHorn — Disk. -/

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

theorem scale_disk (hr : ‖η₁‖ ≤ 2) (hx : x ∈ ball (0:ℂ) (3/2)) :
    η₁ * (criticalValue*x) ∈ ball (0:ℂ) (1/2) := by
  rw [mem_ball_zero_iff,norm_mul,norm_mul,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  have ha := mul_le_mul_of_nonneg_right hr (show 0 ≤ (4/27)*‖x‖ by positivity)
  linarith [mem_ball_zero_iff.mp hx]

theorem disk (hφ : ParabolicReturn.Normalized φ) (hr : ‖η₁‖ ≤ 2) :
    ball (0:ℂ) (3/2) ⊆ domain φ η₁ := by
  intro x hx
  exact Set.image_mono ParabolicReturn.domain_sub (hφ.based.contains (scale_disk hr hx))

theorem bounded (hφ : ParabolicReturn.Normalized φ) (hr : ‖η₁‖ ≤ 2)
    (hx : x ∈ ball (0:ℂ) (3/2)) : ‖project φ η₁ x‖ ≤ 4374 := by
  rw [project,norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue],
    div_le_iff₀ (by norm_num)]
  linarith [(base_data hφ.based.base).bounded _ (scale_disk hr hx)]

theorem joint (hg : Normalizers G S) (ha : AnalyticOnNhd ℂ A S)
    (hs : ∀ p ∈ S, ‖A p‖ ≤ 2) :
    AnalyticOnNhd ℂ (uncurry fun p => project (G p) (A p))
      (S ×ˢ ball (0:ℂ) (3/2)) := by
  intro p hp
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => A q.1 * (criticalValue*q.2)) p :=
    ((ha _ hp.1).comp (f := Prod.fst) analyticAt_fst).fun_mul
      (analyticAt_const.fun_mul analyticAt_snd)
  exact ((hg.common_disk (p.1,A p.1*(criticalValue*p.2)) ⟨hp.1,scale_disk (hs _ hp.1) hp.2⟩).comp
    (f := fun q : ℂ × ℂ => (q.1,A q.1 * (criticalValue*q.2)))
    (analyticAt_fst.prod hc)).div_const

end LeanLibrary.LiftedHorn
