module

public import LeanLibrary.ComplexDynamics.Schleicher.CantorGap

/-! The two rational rays above a dyadic value under tuning. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.MarkedWake
open LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root LeanLibrary.TrappedReturn
open LeanLibrary.RayExceptions LeanLibrary.ParameterFibers LeanLibrary.PeriodicParameterLanding
open LeanLibrary.Tuning.CriticalRay LeanLibrary.WindowFrontier LeanLibrary.WindowPullback

variable {x z u v s : ℂ} {U : Set ℂ}
variable {P : Root} {α β : ℝ} {a b d w : ℂ} {m : ℕ}
variable {j i : ℕ}
variable {l t q : ℝ}
variable {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}

/-- Each untuned attachment value has exactly one such direction. -/
def TipAngle (x u : ℂ) : Prop :=
  ‖u‖ = 1 ∧ (∃ i : ℕ, squareIter i u = 1) ∧ ParameterLands u x

theorem cusp_tip : TipAngle (1/4) 1 := by
  refine ⟨norm_one,⟨0,by simp [squareIter]⟩,?_⟩
  exact (ParameterFibers.mem_grid_fiber (by decide : 0 < 1) |>.mp
    (by rw [(ParameterFibers.cusp_fiber (by decide : 0 < 1)).2]; simp)).2

theorem TipAngle.unique (h : TipAngle x u) (k : TipAngle x v) : u = v := by
  have aux {a b : ℂ} (ha : TipAngle x a) (hb : TipAngle x b) (hn : a ≠ 1) : a = b := by
    obtain ⟨hu,⟨_,hd⟩,hl⟩ := ha
    have hi := landing_in_impression hu hl
    exact dyadic_unique_access hu hn hd hi (mem_periodic (tip_member hu hl))
      (dyadic_not_root hu hn hd hi) hb.1 hb.2.2
  by_cases hn : u = 1
  · by_cases hm : v = 1
    · exact hn.trans hm.symm
    exact (aux k h hm).symm
  exact aux h k hn

theorem tip_iff_angle : x ∈ attachmentTips ↔ ∃ u, TipAngle x u := by
  constructor
  · rintro (he|⟨u,hu,_,hn,hl⟩)
    · rw [show x = 1/4 from he]; exact ⟨_,cusp_tip⟩
    exact ⟨u,hu,hn,hl⟩
  rintro ⟨u,hu,h,hl⟩
  by_cases he : u = 1
  · rw [he] at hl
    exact Or.inl (parameter_landing_unique hl cusp_tip.2.2)
  exact Or.inr ⟨u,hu,he,h,hl⟩

theorem rational_direction (hu : ‖u‖ = 1) (hm : 0 < m)
    (he : periodicDirection m (squareIter i u)) : ∃ t : ℚ, direction (t:ℝ) = u := by
  obtain ⟨t,_,rfl⟩ := normalized_direction hu
  obtain ⟨k,hk⟩ := equal_phase_period (show direction (angleAfter m (angleAfter i t)) =
      direction (angleAfter i t) by rw [angle_power,angle_power]; exact he.2)
  have hn := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hm.ne').ne'
  refine ⟨(k:ℚ)/((2^m-1)*2^i),congrArg direction ?_⟩
  push_cast
  apply (div_eq_iff (mul_ne_zero hn (by positivity))).mpr
  unfold angleAfter at hk
  linear_combination -hk

/-- Rational landing data for a ray in the angular Cantor set.
The cusp is handled by the characteristic pair of the copy. -/
theorem lift_tip_angle (hw : WakeData α β m P.point)
    (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H)
    (d : mandelbrotSet) (hu : u ∈ angularCantor α β m) (ht : TipAngle d (A u)) :
    (∃ t : ℚ, direction (t:ℝ) = u) ∧ ParameterLands u (P.onM d) := by
  obtain ⟨hv,⟨j,hj⟩,hl⟩ := ht
  have he := (ha.anchor_iff hw hh (cantor_forward hu j)).mp ((ha.iterate hu j).trans hj)
  have hp : periodicDirection (m+1) (squareIter ((m+1)*j) u) :=
    ⟨cantor_unit (cantor_forward hu j),(endpoint_fixed hw he).eq⟩
  refine ⟨rational_direction (cantor_unit hu) (Nat.succ_pos _) hp,?_⟩
  by_cases h : A u = 1
  · obtain he' := (ha.anchor_iff hw hh hu).mp h
    rw [h] at hl
    have hd : d = ⟨1/4,cusp_parameter⟩ := Subtype.ext (parameter_landing_unique hl cusp_tip.2.2)
    rw [hd,P.onM_cusp]
    rcases he' with he'|he'
    · rw [show u = direction α from he']; exact hw.left
    rw [show u = direction β from he']
    exact hw.right
  obtain ⟨hL,hN,_⟩ := dyadic_dynamic hv h hj hl
  have hn : (d:ℂ) ≠ 1/4 := dyadic_not_root hv h hj (landing_in_impression hv hl) cusp
  exact lift_parameter hw d.2 hN hn ha hh hu (Nat.succ_pos _) hp hL.landing
    ((P.wake_action hw).mp (P.onM_spec d))

/-- The two lifts are specified before choosing an exterior parameter.
Further rays outside the Cantor set need not be excluded. -/
structure TipPair (α β : ℝ) (m : ℕ) (A : ℂ → ℂ) (d u v : ℂ) : Prop where
  ne : u ≠ v
  left : u ∈ angularCantor α β m
  right : v ∈ angularCantor α β m
  equal : A u = A v
  angle : TipAngle d (A u)

theorem tip_pair (hw : WakeData α β m w) (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H)
    (hd : d ∈ attachmentTips) : ∃ u v, TipPair α β m A d u v := by
  obtain ⟨z,hz⟩ := tip_iff_angle.mp hd
  obtain ⟨_,hk⟩ := hz.2.1
  obtain ⟨u,v,hn,he⟩ := ha.dyadic hw hh hk
  obtain ⟨hu,hv⟩ := pair_subset_iff.mp he.symm.subset
  exact ⟨u,v,hn,hu.1,hv.1,hu.2.trans hv.2.symm,hu.2.symm ▸ hz⟩

theorem TipPair.exact (h : TipPair α β m A d u v)
    (hw : WakeData α β m w) (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H) :
    {z ∈ angularCantor α β m | TipAngle d (A z)} = {u,v} := by
  have he : {z ∈ angularCantor α β m | TipAngle d (A z)} =
      {z ∈ angularCantor α β m | A z = A u} := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.unique h.angle⟩,
      fun hz => ⟨hz.1,by rw [hz.2]; exact h.angle⟩⟩
  obtain ⟨_,hk⟩ := h.angle.2.1
  obtain ⟨s,t,hn,hst⟩ := ha.dyadic hw hh hk
  rw [he]
  refine Eq.symm (eq_of_subset_of_ncard_le
    (pair_subset_iff.mpr ⟨⟨h.left,rfl⟩,⟨h.right,h.equal.symm⟩⟩) ?_ ?_)
  · rw [hst,ncard_pair hn,ncard_pair h.ne]
  rw [hst]
  exact (finite_singleton _).insert _

theorem CantorGap.landing (h : CantorGap α β m l q)
    (hw : WakeData α β m P.point) (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H) :
    ∃ d : mandelbrotSet, TipPair α β m A d (direction l) (direction q) ∧
      ParameterLands (direction l) (P.onM d) ∧ ParameterLands (direction q) (P.onM d) := by
  obtain ⟨he,k,hk⟩ := h.project hw ha hh
  have hu := ha.unit h.left
  have hl : ∃ x, ParameterLands (A (direction l)) x := by
    by_cases hn : A (direction l) = 1
    · rw [hn]; exact ⟨_,cusp_tip.2.2⟩
    exact (dyadic_lands hu hn hk).exists
  obtain ⟨x,hx⟩ := hl
  let d : mandelbrotSet := ⟨x,tip_member hu hx⟩
  have ht : TipAngle d (A (direction l)) := ⟨hu,⟨_,hk⟩,hx⟩
  exact ⟨d,⟨arc_end_distinct h.lower h.upper,h.left,h.right,he,ht⟩,
    (lift_tip_angle hw ha hh d h.left ht).2,
    (lift_tip_angle hw ha hh d h.right (he ▸ ht)).2⟩

end LeanLibrary.Schleicher
