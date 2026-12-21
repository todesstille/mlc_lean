module

public import LeanLibrary.ComplexDynamics.Tuning.VertexAccess
public import LeanLibrary.ComplexDynamics.Tuning.IndividualMarks

/-! Rigidity of the angle assigned to an individual landing ray.
The dynamical plane does not need a global ray model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.ClosedRay LeanLibrary.RayPersistence
open LeanLibrary.FullPrimaryPortrait LeanLibrary.MovingRayTurn LeanLibrary.MilnorGeometry LeanLibrary.PhaseCoincidence
open LeanLibrary.MarkedWake LeanLibrary.TrappedReturn LeanLibrary.SatelliteNesting LeanLibrary.MarkedStraightening
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization

variable {A : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {U D V J : Set ℂ}
variable {c d w x y u v z : ℂ} {m : ℕ} {α β : ℝ}

namespace CriticalRay

variable {G : ℂ ≃ₜ ℂ} {a e : ℂ}
  (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
  (hd : d ∈ mandelbrotSet)
  (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
  (hA : AccessMap α β m a e G A)
  (hG : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) J) e G)

include M hd hH in
theorem advance (hu : u ∈ angularCantor α β m)
    (hl : landsAt c u z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) :
    landsAt c (squareIter (m+1) u) ((quadraticMap c)^[m+1] z) ∧
    v^2 ∈ allAccess (seriesAt d) (H ((quadraticMap c)^[m+1] z)) ∧
    AccessImage c d H (squareIter (m+1) u) (v^2) := by
  have hc := M.marked.gap.landing.parameter
  have hz := cantor_lands M hc hu hl
  obtain ⟨_,_,hi,he⟩ := hH.topological.conjugates
  have hh := he _ (hi hz)
  have hs := ray_after (show RayEnd c (seriesAt c) _ z from
    ⟨chosen_chart hc,cantor_unit hu,hl⟩) hc (m+1)
  have ht := next_end (ray_after (show RayEnd d (seriesAt d) _ (H z) from
    ⟨chosen_chart hd,hv.1,hv.2⟩) hd 1)
  rw [← hh] at ht
  exact ⟨hs.landing,⟨ht.unit,ht.landing⟩,him.step hc hd hH.topological hz ⟨cantor_unit hu,hl⟩⟩

include hw M hd hH in
theorem anchor (hu : u ∈ angularCantor α β m)
    (hl : landsAt c u z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) :
    v = 1 ↔ u ∈ ({direction α,direction β} : Set ℂ) := by
  constructor
  · rintro rfl
    have he := H.injective (landing_unique hv.2 (individual_marks hw M hd hH).2.2.1)
    exact vertex_access hw M hu (he ▸ hl)
  intro he
  have hh := (advance M hd hH hu hl hv him).2.2
  rw [(endpoint_fixed hw he).eq] at hh
  have hs := him.unique hh
  rw [sq] at hs
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (hv.1.trans_ne one_ne_zero))
    (hs.symm.trans (mul_one _).symm)

private theorem distinct_images {r s b t : ℂ} (ha : AccessImage c d H r s)
    (hb : AccessImage c d H b t) (hn : s ≠ t) : r ≠ b := by
  rintro rfl
  exact hn (ha.unique hb)

include hw M hd hH hA hG in
theorem single_bit (hu : u ∈ angularCantor α β m)
    (hl : landsAt c u z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) : circleBit (A u) = circleBit v := by
  have hs := (hA.anchor_iff hw hG hu).trans (anchor hw M hd hH hu hl hv him).symm
  obtain ⟨hl',hv',hi'⟩ := advance M hd hH hu hl hv him
  have hf := anchor hw M hd hH (shifted_cantor hu) hl' hv' hi'
  have he : (A u)^2 = 1 ↔ v^2 = 1 := by
    rw [← hA.step _ hu,hA.anchor_iff hw hG (shifted_cantor hu),hf]
  by_cases hh : v^2 = 1
  · have hb := he.mpr hh
    by_cases hz : A u = 1
    · rw [hz,hs.mp hz]
    have hn' := mt hs.mpr hz
    rw [← one_pow (2 : ℕ),sq_eq_sq_iff_eq_or_eq_neg] at hh hb
    rw [hb.resolve_left hz,hh.resolve_left hn']
  have h₁ : 1 ≠ v := by rintro rfl; exact hh (one_pow _)
  have h₂ : v ≠ -1 := by rintro rfl; exact hh (by norm_num)
  have h₃ : (-1:ℂ) ≠ 1 := by norm_num
  have hwin : u ∈ openWindows α β m := by
    by_contra hno
    exact hh (hf.mpr (window_edge hw (by simpa [squareIter] using hu 0) hno))
  have hc := M.marked.gap.landing.parameter
  have hz := cantor_lands M hc hu hl
  obtain ⟨ha,hb,_⟩ := individual_marks hw M hd hH
  have ht := oriented_transfer hc hd hH.plane (image_outside hH.topological)
    hz.1 (show H z ∈ filled d by
      rw [← hH.topological.filled_image]; exact mem_image_of_mem H hz)
  rw [hA.bit hw hG hu (mt he.mp hh),circleBit,ite_eq_right h₂]
  exact read_of_order hw hwin
    (ht.cyclic_order (ha.radial M.marked.gap.landing.left.unit norm_one)
      (him.radial (cantor_unit hu) hv.1) (hb.radial M.marked.piece.left.unit (by simp))
      (distinct_images ha him h₁) (distinct_images him hb h₂) (distinct_images hb ha h₃) h₁ h₂ h₃)

include hw M hd hH hA hG in
theorem individual_angle (hu : u ∈ angularCantor α β m)
    (hl : landsAt c u z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) : A u = v := by
  refine bit_injective (hA.unit hu) hv.1 ?_
  intro i
  induction i generalizing u v z with
  | zero =>
    simpa [squareIter] using single_bit hw M hd hH hA hG hu hl hv him
  | succ i ih =>
    obtain ⟨hl',hv',hi'⟩ := advance M hd hH hu hl hv him
    have hh := ih (shifted_cantor hu) hl' hv' hi'
    rw [hA.step _ hu,shift,shift] at hh
    exact hh

include hw M hd hH hA hG in
/-- If the target access avoids the critical point at positive times,
its landing point is forced. A hit of zero on the transported
orbit would itself admit path transfer because zero never returns. -/
theorem individual_landing {b : ℂ} (hd' : NoReturn d) (hu : u ∈ angularCantor α β m)
    (hl : landsAt c u z) (hb : landsAt d (A u) b)
    (havoid : ∀ i : ℕ, (quadraticMap d)^[i+1] b ≠ 0) : H z = b := by
  have hc := M.marked.gap.landing.parameter
  have hz := cantor_lands M hc hu hl
  have hs := trapped_cycle M.piece
  have hi := image_subset_iff.mp hs.onto.subset
  have step (i : ℕ) (hnz : ∀ n : ℕ, (quadraticMap d)^[n+1] ((quadraticMap d)^[i] (H z)) ≠ 0) :
      (quadraticMap d)^[i] (H z) = (quadraticMap d)^[i] b := by
    obtain ⟨_,_,hi',he⟩ := conjugate_power hH.topological
      ((differentiable_quadraticMap c).iterate _).continuous hi i
    have hh := he z (hi' hz)
    rw [← iterate_mul] at hh
    rw [← hh] at hnz ⊢
    have hl' := ray_after (show RayEnd c (seriesAt c) u z from
      ⟨chosen_chart hc,cantor_unit hu,hl⟩) hc ((m+1)*i)
    have hv' := ray_after (show RayEnd d (seriesAt d) (A u) b from
      ⟨chosen_chart hd,hA.unit hu,hb⟩) hd i
    have hu' := cantor_forward hu i
    obtain ⟨v,hv,him⟩ := path_transfer hc hd hH.topological
      (cantor_lands M hc hu' hl'.landing) hnz ⟨hl'.unit,hl'.landing⟩
    have heq := individual_angle hw M hd hH hA hG hu' hl'.landing hv him
    rw [hA.iterate hu] at heq
    subst v
    exact landing_unique hv.2 hv'.landing
  apply step 0
  intro i
  rw [iterate_zero_apply]
  intro hzero
  apply havoid i
  rw [← step (i+1) (by
    intro n
    rw [hzero,iterate_succ_apply,show quadraticMap d 0 = d by simp [quadraticMap_def]]
    exact no_zero hd' n)]
  exact hzero

end CriticalRay

end LeanLibrary.Tuning
