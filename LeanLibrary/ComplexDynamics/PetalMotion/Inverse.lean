module

public import LeanLibrary.ComplexDynamics.PetalMotion.Labels

/-! Holomorphic continuation of a tracked inverse through a moving univalence disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalMotion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.PetalExtension LeanLibrary.MovingMark
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S T : Set ℂ} {H L E K : ℂ → ℂ → ℂ} {A v₀ : ℂ → ℂ} {p q : ℂ}
variable {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem shifted_near (hx : Safe f x) (hb : ‖b-1‖ < allowance)
    (hu : ‖u-x‖ < allowance) (hc : ‖x-y‖ < rad/8) : b*u ∈ ball y (rad/2) := by
  have hh : ‖u‖ ≤ 1/4 := by
    unfold allowance rad at hu
    linarith [hx.small,norm_le_norm_sub_add u x]
  have ht := norm_add_le ((b-1)*u) (u-x)
  rw [show (b-1)*u + (u-x) = b*u-x by ring,norm_mul] at ht
  rw [mem_ball,dist_eq_norm]
  unfold allowance at hb hu
  linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (b-1)),rad_pos,
    norm_sub_le_norm_sub_add_norm_sub (b*u) x y]

theorem center_inclusion (hc : ‖x-y‖ < rad/8) :
    ball y (rad/2) ⊆ ball x rad := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz ⊢
  rw [norm_sub_rev] at hc
  linarith [norm_sub_le_norm_sub_add_norm_sub z y x,rad_pos]

variable (h : Base H S)

include h in
theorem Base.bounded (ht : T ⊆ S) (ho : IsOpen T) (hk : IsOpen (ball y ε))
    (hi : ball y ε ⊆ ball (0:ℂ) (1/2)) :
    MovingMark.Bounded H T (ball y ε) 648 := by
  refine ⟨ho,hk,fun q hq z hz => (base_data (h.base q (ht hq))).analytic _ (hi hz),
    ?_,fun q hq z hz => (base_data (h.base q (ht hq))).bounded _ (hi hz)⟩
  intro z hz q hq
  exact (h.joint _ ⟨ht hq,hi hz⟩).comp (f := fun u => (u,z))
    (analyticAt_id.prod analyticAt_const)

include h in
theorem Base.inverse (ha : AnalyticOnNhd ℂ A S) (hb : ∀ p ∈ S, ‖turn (A p)-1‖ < allowance)
    (hx : ∀ p ∈ S, Safe (H p) (X p)) (hc : ∀ p ∈ S, ContinuousAt X p)
    (hu : ∀ p ∈ S, ‖U p-X p‖ < allowance)
    (he : ∀ p ∈ S, twist (H p) (turn (A p)) (U p) = V p)
    (hv : AnalyticOnNhd ℂ V S) : AnalyticOnNhd ℂ U S := by
  intro p hp
  obtain ⟨r,hr,hg⟩ := Metric.continuousAt_iff.mp (hc p hp) (rad/8) (by linarith [rad_pos])
  let T := S ∩ ball p r
  let D := ball (X p) (rad/2)
  have ht : T ⊆ S := inter_subset_left
  have ho : IsOpen T := h.domain.inter isOpen_ball
  have hm : p ∈ T := ⟨hp,mem_ball_self hr⟩
  have hs (q) (hq : q ∈ T) : ‖X q-X p‖ < rad/8 := by
    rw [← dist_eq_norm];exact hg (mem_ball.mp hq.2)
  have hd : D ⊆ ball (0:ℂ) (1/2) := by
    intro z hz
    exact mem_ball_zero_iff.mpr (by linarith [(hx p hp).near (center_inclusion (hs p hm) hz)])
  have hi (q) (hq : q ∈ T) : InjOn (H q) D :=
    ((hx q hq.1).disk (h.base q hq.1)).injective.mono (center_inclusion (hs q hq))
  have hy : MapsTo (fun q => turn (A q)*U q) T D :=
    fun q hq => shifted_near (hx q hq.1) (hb q hq.1) (hu q hq.1) (hs q hq)
  have hy' := (h.bounded ht ho isOpen_ball hd).analytic_mark hi hy
    (fun q hq => he q hq.1) (hv.mono ht)
  have ha' := (turn_jet.1 _ (mem_univ _)).comp (ha p hp)
  apply ((hy' p hm).div ha' (turn_ne _)).congr
  exact Eventually.of_forall fun q => mul_div_cancel_left₀ (U q) (turn_ne (A q))

include h in
theorem Base.tracked_inverse (ha : AnalyticOnNhd ℂ A S)
    (hb : ∀ p ∈ S, ‖turn (A p)-1‖ < allowance)
    (hl : ∀ p ∈ S, Label (H p) (L p)) (hw : w ∈ target)
    (ht : ∀ p ∈ S, Follows (H p) (L p) (turn (A p)) n w (U p))
    (hv : AnalyticOnNhd ℂ (fun p => (twist (H p) (turn (A p)))^[n] (U p)) S) :
    AnalyticOnNhd ℂ U S := by
  induction n generalizing U w with
  | zero => exact hv
  | succ n ih =>
    let V := fun p => twist (H p) (turn (A p)) (U p)
    have hm (p) (hp : p ∈ S) : Follows (H p) (L p) (turn (A p)) n (w+1) (V p) := by
      intro i hi
      have hh := ht p hp (i+1) (Nat.succ_lt_succ hi)
      rw [iterate_succ_apply,show w+((i+1:ℕ):ℂ) = w+1+i by push_cast;ring] at hh
      exact hh
    have hg := ih (shift_target hw) hm hv
    refine h.inverse (X := fun p => L p w) ha hb (fun _ hp => (hl _ hp).safe _ hw)
      (fun _ hp => h.continuous hl hp hw) ?_ (fun _ _ => rfl) hg
    intro p hp
    simpa only [iterate_zero_apply,Nat.cast_zero,add_zero] using ht p hp 0 (Nat.zero_lt_succ _)

end LeanLibrary.PetalMotion
