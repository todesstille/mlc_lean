module

public import LeanLibrary.ComplexDynamics.Tuning.IndividualAngle
public import LeanLibrary.ComplexDynamics.Tuning.WakeAction

/-! Preperiodic critical values have unique marked lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.ClosedRay LeanLibrary.RayPersistence
open LeanLibrary.MovingRayTurn LeanLibrary.MilnorGeometry LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.MarkedStraightening
open LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.TrappedReturn LeanLibrary.SemicircleLift LeanLibrary.ParabolicRayLimit LeanLibrary.ParameterHeight

variable {A : ℂ → ℂ} {J : Set ℂ}
variable {c d w x u v : ℂ} {m i p : ℕ} {α β : ℝ}

namespace CriticalRay

/-- A rational access of any preperiodic landing point. -/
theorem pull_access (hd : d ∈ mandelbrotSet) (hp : 0 < p) (hv : ‖v‖ = 1)
    (he : periodicDirection p (squareIter i v)) (hl : landsAt d v (quadraticMap d x)) :
    ∃ u, ‖u‖ = 1 ∧ u^2 = v ∧ landsAt d u x := by
  obtain ⟨a,_,ha⟩ := normalized_direction hv
  let u := direction (a/2)
  have hu : ‖u‖ = 1 := direction_norm _
  have hs : u^2 = v := by
    unfold u
    rw [← direction_mul]
    norm_num
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have heq : squareIter (i+1) u = squareIter (i+1+p) u := by
    rw [show i+1+p = i+p+1 by omega,← shift,← shift,hs,square_comp i p,he.2]
  obtain ⟨z,_,hz,_⟩ := eventual_ray_lands (chosen_chart hd).toExternalSeries hu
    (show i+1 < i+1+p by omega) heq
  have hr : RayEnd d (seriesAt d) u z := ⟨chosen_chart hd,hu,hz⟩
  have hf := next_end (ray_after hr hd 1)
  rw [hs] at hf
  have ht := landing_unique hf.landing hl
  simp only [quadraticMap_def,add_left_inj] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
  · exact ⟨u,hu,hs,hz⟩
  · exact ⟨-u,by rw [norm_neg,hu],by rw [neg_sq,hs],by simpa [landsAt] using (negative_end hr).landing⟩

theorem backward_access (hd : d ∈ mandelbrotSet) (hp : 0 < p) (hv : periodicDirection p v)
    (hl : landsAt d v ((quadraticMap d)^[i] x)) :
    ∃ u, ‖u‖ = 1 ∧ squareIter i u = v ∧ landsAt d u x := by
  induction i generalizing x with
  | zero => exact ⟨v,hv.1,by simp [squareIter],hl⟩
  | succ i ih =>
    rw [iterate_succ_apply] at hl
    obtain ⟨a,ha,he,hl'⟩ := ih hl
    obtain ⟨u,hu,hs,hh⟩ := pull_access hd hp ha (i := i) (by rwa [he]) hl'
    exact ⟨u,hu,by rw [← shift,hs,he],hh⟩

theorem accessible (hd : d ∈ mandelbrotSet) (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d))
    (hr : 1 < ‖value p (d,(quadraticMap d)^[i] d)‖) :
    ∃ q, 0 < q ∧ ∃ v, ‖v‖ = 1 ∧ periodicDirection q (squareIter i v) ∧ landsAt d v d := by
  obtain ⟨q,hq,v,hv,hl⟩ := repelling_periodic_access (chosen_chart hd) hp hx.eq hr
  have hn := Nat.mul_pos hp hq
  obtain ⟨u,hu,he,hh⟩ := backward_access hd hn hv hl
  exact ⟨p*q,hn,u,hu,by rwa [he],hh⟩

theorem finite_inside (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d)) : d ∈ mandelbrotSet := by
  open LeanLibrary.ReturnHeights LeanLibrary.ExternalPotential in
    have hh := quadratic_height d ((quadraticMap d)^[i] d) p
    rw [hx.eq,quadratic_height] at hh
    have hz := mul_left_cancel₀ (sub_ne_zero.mpr
      (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hp.ne').ne')
      (show (2^p - 1) * (2^i * potential d d) = (2^p - 1) * 0 by rw [sub_mul,one_mul,← hh]; ring)
    exact (height_membership d).mp (by simpa [parameterHeight] using hz)

/-- All marked lifts have the same rational dynamical access at the
critical value, so they also have the same parameter access. -/
theorem lift_parameter {a e : ℂ} {G : ℂ ≃ₜ ℂ}
    (hw : WakeData α β m w) (hd : d ∈ mandelbrotSet) (hn : NoReturn d) (hne : d ≠ 1/4)
    (hA : AccessMap α β m a e G A)
    (hG : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) J) e G)
    (hu : u ∈ angularCantor α β m) (hp : 0 < p) (hr : periodicDirection p (squareIter i u))
    (hl : landsAt d (A u) d) (he : StraightensTo α β m w c d) :
    ParameterLands u c := by
  obtain ⟨hc,ht,_,_,_,_,M,H,hH⟩ := he.resolve_left (fun h => hne h.2)
  have ho := (((return_locus_iff hw).mp ht).resolve_left hc).1
  have hm := M.marked.gap.landing.parameter
  have hv := value_normalization M.thick ((M.tests hw ho).1.mp ht) hH.topological
  have hh : squareIter (i+p) u = squareIter i u := (square_comp _ _ _).trans hr.2
  obtain ⟨z,_,hz,_⟩ := eventual_ray_lands (chosen_chart hm).toExternalSeries (cantor_unit hu)
    (show i < i+p by omega) hh.symm
  have h := individual_landing hw M hd hH hA hG hn hu hz hl (fun j => no_zero hn _)
  have hzc := H.injective (h.trans hv.symm)
  exact critical_parameter hm (cantor_unit hu) (hzc ▸ hz) hp hh

theorem rational_unique (hw : WakeData α β m w) (hd : d ∈ mandelbrotSet)
    (hp : 0 < p) (hv : ‖v‖ = 1) (hr : periodicDirection p (squareIter i v))
    (hl : landsAt d v d) : ∃! c, StraightensTo α β m w c d := by
  have hh : squareIter (i+p) v = squareIter i v := (square_comp _ _ _).trans hr.2
  obtain ⟨hb,hn⟩ := critical_boundary hd hv hl hp hh
  have hne : d ≠ 1/4 := by
    rintro rfl
    have ht := critical_relation hd hv hl hh
    rw [add_comm,iterate_add_apply] at ht
    exact neutral_no_visit one_pos norm_one cusp_label hp
      (show IsPeriodicPt _ _ _ from ht.symm) ⟨i,rfl⟩
  obtain ⟨a,J,G,A,hG,hA⟩ := reference_access hw
  obtain ⟨b,hb',he⟩ := (hA.periodic_grid hw hG hp).surjOn ((mem_directions hp).mpr hr)
  obtain ⟨u,hu,hs,hv'⟩ := hA.branch_lift hw hb'.1.2 he.symm
  have hper : periodicDirection ((m+1)*p) (squareIter ((m+1)*i) u) := by
    rw [hs]
    exact hb'.1.1
  have h (c : ℂ) (hc : StraightensTo α β m w c d) : ParameterLands u c :=
    lift_parameter hw hd hn hne hA hG hu (Nat.mul_pos (Nat.succ_pos _) hp) hper
      (by rwa [hv']) hc
  obtain ⟨c,_,hc⟩ := boundary_lift hw hb
  exact ⟨c,hc,fun c' hc' => tendsto_nhds_unique (h c' hc') (h c hc)⟩
/-- A finite critical orbit gives a component or a rational access at the critical value. -/
theorem location (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d)) :
    d ∈ componentUnion ∨ (d ∈ mandelbrotSet ∧ NoReturn d ∧
      ∃ q, 0 < q ∧ ∃ v, ‖v‖ = 1 ∧ periodicDirection q (squareIter i v) ∧ landsAt d v d) := by
  by_cases hn : NoReturn d
  · have hd := finite_inside hp hx
    let x := (quadraticMap d)^[i] d
    let k := minimalPeriod (quadraticMap d) x
    have hk : 0 < k := hx.minimalPeriod_pos hp
    have hper : IsPeriodicPt (quadraticMap d) k x := isPeriodicPt_minimalPeriod _ _
    have hi : IsIntegral ℤ d := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
      (Polynomial.aeval_X d) (show i < p+i by omega) (by rw [iterate_add_apply,hx.eq])
    rcases (integral_not_neutral hi hk hper).lt_or_gt with ha|hr
    · have hD : d ∈ locus k := ⟨x,hk,rfl,ha⟩
      exact .inl ⟨k,region k d,⟨d,hD,rfl⟩,subset_closure (mem_connectedComponentIn hD)⟩
    obtain ⟨q,hq,v,hv,he,hl⟩ := accessible hd hk (i := i) hper hr
    exact .inr ⟨hd,hn,q,hq,v,hv,he,hl⟩
  unfold NoReturn at hn
  push Not at hn
  obtain ⟨k,hk,h⟩ := hn
  obtain ⟨l,D,_,hD,hd⟩ := return_center_component hk (center_of_return h)
  exact .inl ⟨l,D,hD,subset_closure hd⟩

/-- All eventual critical relations, including nonminimal descriptions
of the preperiod and period. The target need not be assumed to lie in M. -/
theorem eventually_unique (hw : WakeData α β m w) (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d)) :
    ∃! c, StraightensTo α β m w c d := by
  rcases location hp hx with h|⟨hd,_,_,hq,_,hv,he,hl⟩
  · exact union_unique hw h
  · exact rational_unique hw hd hq hv he hl

/-- Finite critical orbit in the usual convention, starting at zero. -/
def PostcriticallyFinite (d : ℂ) : Prop := (range fun n : ℕ => (quadraticMap d)^[n] 0).Finite

theorem finite_relation (hd : PostcriticallyFinite d) :
    ∃ i p : ℕ, 0 < p ∧ IsPeriodicPt (quadraticMap d) p ((quadraticMap d)^[i] d) := by
  have hn : ¬ Injective (fun n : ℕ => (quadraticMap d)^[n] 0) :=
    fun hi => (Set.infinite_range_of_injective hi) hd
  obtain ⟨i,j,he,hn'⟩ := Function.not_injective_iff.mp hn
  have hh : ∃ a b : ℕ, a < b ∧ (quadraticMap d)^[a] 0 = (quadraticMap d)^[b] 0 := by
    rcases hn'.lt_or_gt with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨a,b,hab,h⟩ := hh
  have hx : IsPeriodicPt (quadraticMap d) (b-a) ((quadraticMap d)^[a] 0) := by
    change (quadraticMap d)^[b-a] ((quadraticMap d)^[a] 0) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel hab.le,h]
  have hs := hx.apply_iterate 1
  rw [← iterate_add_apply,add_comm,iterate_succ_apply,quadraticMap_zero_right] at hs
  exact ⟨a,b-a,by omega,hs⟩

/-- Milnor 8.2, uniqueness of the inverse at every postcritically
finite target, with no restriction on the wake, preperiod or period. -/
theorem postcritical_unique (hw : WakeData α β m w) (hd : PostcriticallyFinite d) :
    ∃! c, StraightensTo α β m w c d := by
  obtain ⟨_,_,hp,hx⟩ := finite_relation hd
  exact eventually_unique hw hp hx

end CriticalRay

end LeanLibrary.Tuning
