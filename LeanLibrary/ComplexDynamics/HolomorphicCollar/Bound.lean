module

public import LeanLibrary.ComplexDynamics.SampleContinuation.Result

/-! Spatial bounds on compact subdisks of the model collar. -/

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

variable {φ : ℂ → ℂ}

theorem chart_data (d : ParabolicReturn.Normalized φ) :
    Disk (φ ∘ L) 0 0.999 ∧ (φ ∘ L) 0 = 0 ∧ deriv (φ ∘ L) 0 = deriv L 0 := by
  have hsub : ball (0:ℂ) 0.999 ⊆ ball (0:ℂ) 1 := ball_subset_ball (by norm_num)
  have hl := chart_analytic.mono hsub
  have hm : MapsTo L (ball 0 0.999) collar := fun _ hz => mem_image_of_mem L hz
  have h₀ : L 0 = 0 := by simp [L]
  refine ⟨⟨by norm_num,fun _ hz => (d.analytic _ (hm hz)).comp (hl _ hz),
    d.injective.comp (chart_inj.mono hsub) hm⟩,by simp [h₀,d.map_zero],?_⟩
  have hc := d.analytic (L 0) (hm (mem_ball_self (by norm_num)))
  rw [deriv_comp _ hc.differentiableAt (hl _ (mem_ball_self (by norm_num))).differentiableAt,
      h₀,d.deriv_zero,one_mul]

theorem on_disk (d : ParabolicReturn.Normalized φ) (hr : r < 0.999)
    (hz : z ∈ closedBall (0:ℂ) r) :
    ‖φ (L z)‖ ≤ r * ‖deriv L 0‖ / (1-r/0.999)^2 := by
  obtain ⟨hd,h₀,he⟩ := chart_data d
  have hb := (hd.bounds (closedBall_subset_ball hr hz)).2
  rw [h₀,he,sub_zero,sub_zero,comp_apply] at hb
  have hl := mem_closedBall_zero_iff.mp hz
  have ht : 0 < 1-r/0.999 := sub_pos.mpr ((div_lt_one (by norm_num)).mpr hr)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖φ (L z)‖ * (1-‖z‖/0.999)^2 := by gcongr
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem bounded (hd : ∀ p ∈ S, ParabolicReturn.Normalized (F p)) (hz : z ∈ ball (0:ℂ) 0.999) :
    ∃ r > 0, ∃ M ≥ 0,
    (∀ p ∈ S, AnalyticOnNhd ℂ (F p ∘ L) (closedBall z r)) ∧
    (∀ p ∈ S, ∀ u ∈ closedBall z r, ‖(F p ∘ L) u‖ ≤ M) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have h₀ := (norm_nonneg z).trans hr.le
  have hw : closedBall z (r-‖z‖) ⊆ closedBall (0:ℂ) r := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le w z]
  refine ⟨_,sub_pos.mpr hr,r * ‖deriv L 0‖ / (1-r/0.999)^2,by positivity,?_,?_⟩
  · exact fun p hp => (chart_data (hd p hp)).1.analytic.mono (hw.trans (closedBall_subset_ball hr'))
  exact fun p hp _ hu => on_disk (hd p hp) hr' (hw hu)

end LeanLibrary.HolomorphicCollar
