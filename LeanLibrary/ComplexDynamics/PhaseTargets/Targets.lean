module

public import LeanLibrary.ComplexDynamics.PhaseTargets.Solve

/-! PhaseTargets — Targets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseTargets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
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


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem angle_small (B : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ closedBall (0:ℂ) B, angle N t ∈ ball (0:ℂ) r ∧
      AnalyticAt ℂ (angle N) t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B+r⁻¹))]
    with N hn
  intro t ht
  have hh : r⁻¹ < ‖(N:ℂ)-t‖ := by
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re]
    linarith [re_le_norm t,mem_closedBall_zero_iff.mp ht]
  have hne := norm_pos_iff.mp ((inv_pos.mpr hr).trans hh)
  refine ⟨?_,(analyticAt_const.fun_sub analyticAt_id).fun_inv hne⟩
  rw [mem_ball_zero_iff,angle,norm_inv]
  exact (inv_lt_comm₀ (norm_pos_iff.mpr hne) hr).mpr hh

def target (Y : ℂ × ℂ → ℂ) (N : ℕ) (u t : ℂ) := Y (u,angle N t)

variable {Y : ℂ × ℂ → ℂ}

theorem target_ready (B : ℝ) (hk : IsCompact K) (ho : IsOpen S)
    (hy : ∀ u ∈ K, AnalyticAt ℂ Y (u,0)) (hm : ∀ u ∈ K, Y (u,0) ∈ S) :
    ∀ᶠ N : ℕ in atTop, Admissible (target Y N) K S B ∧
      AnalyticOnNhd ℂ (uncurry (target Y N)) (K ×ˢ closedBall 0 (4*B)) := by
  have hh (u) (hu : u ∈ K) : ∀ᶠ p in 𝓝 (u, (0:ℂ)), AnalyticAt ℂ Y p ∧ Y p ∈ S :=
    (hy u hu).eventually_analyticAt.and ((hy u hu).continuousAt.eventually (ho.eventually_mem
      (hm u hu)))
  obtain ⟨r,hr,h⟩ := on_tube hk hh
  filter_upwards [angle_small (4*B) hr] with N hn
  have ha : AnalyticOnNhd ℂ (uncurry (target Y N)) (K ×ˢ closedBall 0 (4*B)) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hn p.2 hp.2
    exact (h p.1 hp.1 _ h₁).1.comp (f := fun q : ℂ × ℂ => (q.1,angle N q.2))
      (analyticAt_fst.prod (h₂.comp analyticAt_snd))
  exact ⟨⟨fun u hu t ht => (h u hu _ (hn t ht).1).2,
    fun u hu t ht => (ha (u,t) ⟨hu,ht⟩).comp (analyticAt_const.prod analyticAt_id),
    ha.continuousOn⟩,ha⟩

end LeanLibrary.PhaseTargets
