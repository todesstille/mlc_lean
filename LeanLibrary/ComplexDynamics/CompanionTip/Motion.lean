module

public import LeanLibrary.ComplexDynamics.CompanionTip.Sheet

/-! CompanionTip — Motion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompanionTip

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

/-- The extra half turn needed for the preimage of the *other*
fixed point is uniformly small, with a matching lower bound. -/
theorem half_turn_size (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
    1/4 ≤ (n:ℝ) * ‖turn (-angle n t/2) - 1‖ ∧
    (n:ℝ) * ‖turn (-angle n t/2) - 1‖ ≤ 10 ∧ 0 < (n:ℝ) ∧ turn (angle n t) ≠ 2 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (turn_comparison ⟨kappa_size.1,kappa_size.2.1⟩ turn_jet.2.1 turn_jet.2.2)
  filter_upwards [angle_small B (lt_min hr (by norm_num : (0:ℝ) < 1/20)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B+1))] with n hn hm
  intro t ht
  have ha := mem_ball_zero_iff.mp (hn t (mem_closedBall_zero_iff.mpr ht)).1
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp ha
  have he := h (y := -angle n t / 2)
    (by rw [dist_zero_right,norm_div,norm_neg,norm_ofNat];linarith [norm_nonneg (angle n t)])
  rw [norm_div,norm_neg,norm_ofNat] at he
  have hn' : 0 < (n:ℝ) := by linarith [norm_nonneg t]
  have hb : 1/2 ≤ (n:ℝ)*‖angle n t‖ := by
    have hu := norm_sub_le (n:ℂ) t
    rw [Complex.norm_natCast] at hu
    rw [angle,norm_inv,← div_eq_mul_inv,le_div_iff₀
      (norm_pos_iff.mpr (CenterRadius.scale_bound hm.le ht).1)]
    linarith
  have hc := (CenterRadius.scale_bound hm.le ht).2
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left he.1 hn'.le],
    by nlinarith [mul_le_mul_of_nonneg_left he.2 hn'.le,norm_nonneg (angle n t)],hn',?_⟩
  intro he'
  have hu := (h (y := angle n t) (by rwa [dist_zero_right])).2
  rw [he',show (2:ℂ)-1=1 by norm_num,norm_one] at hu
  linarith

theorem Sheet.companion (hB : 0 < B) (hr : 0 < r)
    (hs : closedBall u (2*r) ⊆ interior K) :
    ∀ᶠ n : ℕ in atTop, ∀ {P}, Sheet n B K P →
      ∃ w ∈ closedBall u r,
        w = turn (-angle n (P w)/2)*u ∧
        ‖u‖/4 ≤ (n:ℝ)*dist w u ∧ (n:ℝ)*dist w u ≤ 10*‖u‖ := by
  have hm : ∀ᶠ a : ℂ in 𝓝 0, dist (turn (-a/2)*u) u < r := by
    have hc : Continuous (fun a : ℂ => dist (turn (-a/2)*u) u) := by unfold turn; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [turn_jet.2.1]))
  obtain ⟨ρ,hρ,hh⟩ := Metric.eventually_nhds_iff.mp hm
  filter_upwards [angle_small (4*B) hρ,half_turn_size B] with n hn hv
  intro P hp
  let f (t : ℂ) := turn (-angle n t/2) * u
  have hf (t) (ht : t ∈ closedBall (0:ℂ) (4*B)) : f t ∈ closedBall u r :=
    mem_closedBall.mpr (hh (hn _ ht).1).le
  have hi : closedBall u r ⊆ interior K :=
    (closedBall_subset_closedBall (by linarith)).trans hs
  have hc : MovingPhase.Small (P ∘ f) 0 (2*B) := by
    constructor
    · positivity
    · rw [show 2*(2*B) = 4*B by ring]
      intro t ht
      apply (hp.regular _ (hi (hf t ht))).comp
      exact (analyticAt_const.fun_mul ((hn t ht).2.neg.fun_div analyticAt_const
        (by norm_num))).cexp'.fun_mul analyticAt_const
    · rw [show 2*(2*B) = 4*B by ring,show 2*B/2=B by ring]
      intro t ht
      rw [dist_zero_right]
      exact hp.small _ (interior_subset (hi (hf t ht)))
  obtain ⟨t,⟨ht,he⟩,_⟩ := hc.fixed
  change P (f t) = t at he
  have hw := hf _ (closedBall_subset_closedBall (by linarith) ht)
  refine ⟨f t,hw,by rw [he],?_⟩
  have ht' := hp.small _ (interior_subset (hi hw))
  rw [he] at ht'
  have hu := hv t ht'
  rw [dist_eq_norm,show f t-u = (turn (-angle n t/2)-1)*u by unfold f;ring,
    norm_mul,← mul_assoc,div_eq_mul_one_div,mul_comm ‖u‖]
  exact ⟨mul_le_mul_of_nonneg_right hu.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right hu.2.1 (norm_nonneg _)⟩

end LeanLibrary.CompanionTip
