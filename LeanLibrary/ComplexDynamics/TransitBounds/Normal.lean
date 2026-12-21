module

public import LeanLibrary.ComplexDynamics.MeridianArc.Result

/-! A normal family at exact parabolic time on all compact phase disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitBounds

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
open LeanLibrary.MeridianArc LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def picture (N : ℕ) (t : ℂ) := turn (angle N t) * orbit Qzero (angle N t) N

theorem finite_steps (k : ℕ) :
    ∃ C > 0, ∀ a : ℂ, ‖turn a‖ ≤ 2 → ∀ z ∈ localDisk,
      ‖(twist Qzero (turn a))^[k] z‖ ≤ C := by
  induction k with
  | zero =>
    refine ⟨QuantitativeInverse.radius/4,by unfold QuantitativeInverse.radius;norm_num,?_⟩
    exact fun _ _ _ hz => (mem_ball_zero_iff.mp hz).le
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2*C + (27/16)*(2*C)^2,by positivity,?_⟩
    intro a ha z hz
    let x := turn a * (twist Qzero (turn a))^[k] z
    have hu : ‖x‖ ≤ 2*C := by
      rw [show x = _ from rfl,norm_mul]
      exact mul_le_mul ha (h a ha z hz) (norm_nonneg _) (by norm_num)
    rw [iterate_succ_apply']
    change ‖x+(27/16)*x^2‖ ≤ _
    apply le_trans (norm_add_le _ _)
    rw [norm_mul ((27:ℂ)/16),norm_div,norm_ofNat,norm_ofNat,norm_pow]
    exact add_le_add hu (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (by norm_num))

theorem normal (B : ℝ) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ closedBall (0:ℂ) B,
      AnalyticAt ℂ (picture N) t ∧ ‖picture N t‖ ≤ C := by
  obtain ⟨k,hk,hb⟩ := ((tendsto_natCast_atTop_atTop.eventually far_disk).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B)))).exists
  obtain ⟨C,hC,h⟩ := finite_steps k
  obtain ⟨m,hm⟩ := eventually_atTop.mp hk.2
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff.mp
    (turn_jet.2.2.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖turn 0‖ < 2 by rw [turn_jet.2.1,norm_one];norm_num)))
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (k+m),angle_small B hr] with N hN h'
  intro t hB
  obtain ⟨ha,hh⟩ := h' t hB
  have he : N = k+(N-k) := by omega
  have hu : t - k ∈ closedBall (-(k:ℂ)) ((k:ℝ)/2) := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,sub_add_cancel]
    linarith [mem_closedBall_zero_iff.mp hB]
  have hx := (hm (N-k) (by omega) Qzero (Or.inl rfl) _ hu).2.1
  rw [← change_time he] at hx
  refine ⟨((turn_jet.1 _ (mem_univ _)).comp hh).fun_mul ((analytic_orbit N _).comp hh),?_⟩
  have hv := (ht ha).le
  rw [picture,norm_mul]
  apply mul_le_mul hv _ (norm_nonneg _) (by norm_num)
  unfold orbit CriticalOrbit.post
  generalize angle N t = a at hx hv ⊢
  rw [he,iterate_add_apply]
  exact h _ hv _ hx

end LeanLibrary.TransitBounds
