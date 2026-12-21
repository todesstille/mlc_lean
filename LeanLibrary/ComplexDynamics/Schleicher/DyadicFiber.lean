module

public import LeanLibrary.ComplexDynamics.Schleicher.DyadicAccess

/-! Periodic separation at every nonzero dyadic parameter direction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.Tuning LeanLibrary.MandelbrotUniformization
open LeanLibrary.DiskRadical LeanLibrary.ExternalEscape LeanLibrary.WakeBoundary
open LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.OrbitCut LeanLibrary.GapParameters
open LeanLibrary.ReturnLocus LeanLibrary.ParameterFibers LeanLibrary.CriticalVisits
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorLogarithm LeanLibrary.TowerCriticalVisits
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning.CriticalRay
open LeanLibrary.PeriodicParameterLanding LeanLibrary.ExteriorSector LeanLibrary.SectorFrontier
open LeanLibrary.CyclicSectors LeanLibrary.ClosedRay

variable {x y z u v : ℂ} {B : Set ℂ}
variable {Q R : Root} {α β : ℝ} {a b c w : ℂ} {m n : ℕ}
variable {t s : ℝ} {g : ℂ → ℂ}
variable {j k : ℕ} {e f q : ℝ}

private theorem dyadic_inside (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u x) {Q : Root} (g : Q ≠ cusp)
    (hi : u ∈ gapArc (frame g).a (frame g).b) :
    periodicFiber x ⊆ openWake (frame g).a (frame g).b Q.point := by
  have hm := tip_member hu hl
  have hx := dyadic_not_root hu hn hd (landing_in_impression hu hl)
  have he {R : Root} (h : R ≠ cusp) (ha : u ∈ gapArc (frame h).a (frame h).b) :
      x ∈ side h := by
    have hh := gap_lands_in_wake (frame h).wake hm hl ha
    rw [wake_formula (frame h).wake] at hh
    exact (hh.resolve_left (hx R)).2
  intro c hc
  have hn' : c ≠ Q.point := by
    intro hq
    obtain ⟨R,h,ha,hb⟩ := isolate_dyadic (frame g).wake hu hn hd
    have ht := hb c (hq.symm ▸ (return_locus_compact (frame g).wake).2.2)
    exact hc.2 ((periodic_iff hm hc.1).mpr
      ⟨R,h,hx R,ht.1,fun H => ht.2 (H.mp (he h ha))⟩)
  by_contra hh
  exact hc.2 ((periodic_iff hm hc.1).mpr
    ⟨Q,g,hx Q,hn',fun H => hh (H.mp (he g hi))⟩)

private theorem dyadic_grid_exists (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u x) :
    ∃ (α β : ℝ) (m : ℕ) (w : ℂ) (e f : ℝ),
      GridGap α β m w e f ∧ periodicFiber x ⊆ openWake α β w := by
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (8*(2:ℝ)^n) (1/t)) (by norm_num : (1:ℝ) < 2)
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k ≤ n+k by omega)
  obtain ⟨Q,g,e,f,he,hf,_,_,hg,he',hf',ha,hb,hl',hr⟩ := dyadic_grid ⟨ht0,ht.2⟩ hd
    (max_lt_iff.mp hk).1 ((div_lt_iff₀ ht0).mp ((max_lt_iff.mp hk).2.trans_le h₀))
  refine ⟨_,_,_,_,e,f,⟨(frame g).wake,he',he.trans hf,hf',ha,hb,hl',hr⟩,
    dyadic_inside hu hn hd hl g ?_⟩
  rw [hg]
  exact ⟨t,⟨he,hf⟩,rfl⟩

private theorem dyadic_avoids (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u x) (h : GridGap α β m w e f) (ho : periodicFiber x ⊆ openWake α β w)
    (c : ℂ) (hc : c ∈ periodicFiber x) (j : ℕ) :
    (quadraticMap c)^[j] c ≠ wakeMark α c := by
  intro he
  obtain ⟨_,_,G⟩ := return_at_mark h.wake hc.1 (ho hc)
  have hp : IsPeriodicPt (quadraticMap c) (m+1) ((quadraticMap c)^[j] c) := by
    rw [he]
    change (quadraticMap c)^[m+1] (wakeMark α c) = wakeMark α c
    rw [iterate_succ_apply']
    exact return_tip G.gap
  have hv : 1 < ‖value (m+1) (c,(quadraticMap c)^[j] c)‖ := by rw [he]; exact G.repels
  obtain ⟨q,hq,v,hv',hp',hz⟩ := accessible hc.1 (Nat.succ_pos m) hp hv
  have hh : squareIter (j+q) v = squareIter j v := by rw [square_comp]; exact hp'.2
  have ha := critical_parameter hc.1 hv' hz hq hh
  have hi : IsIntegral ℤ c := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X _) (show j < j+q by omega) (critical_relation hc.1 hv' hz hh).symm
  have heq := dyadic_unique_access hu hn hd (landing_in_impression hu hl) hc (integral_not_root hi) hv' ha
  subst v
  have ha' := ray_after (show RayEnd c (seriesAt c) u c from ⟨chosen_chart hc.1,hu,hz⟩) hc.1 j
  rw [he] at ha'
  have ht : squareIter j u = 1 := by
    have hm := (periodic_multiple hp' (Nat.dvd_mul_right q n)).2
    rw [← square_comp] at hm
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n ≤ j+q*n by
      exact (Nat.le_mul_of_pos_left n hq).trans (Nat.le_add_left _ _))
    rw [hk,square_comp,hd] at hm
    simpa [squareIter] using hm.symm
  rw [ht] at ha'
  have he' := periodic_access_return hc.1 G.gap.landing.orbit ha' G.gap.landing.left
    DividingFixedPoint.one_direction.1.2 (Nat.succ_pos m) (period_of_return G.gap.leftReturn).2
  exact zero_off_arc h.wake (left_mem_Icc.mpr G.gap.lower.le)
    (DividingFixedPoint.one_direction.2 _ (direction_norm _) he')

/-- Each parameter in the periodic fiber satisfies the very same
critical orbit relation, with a bound on the preperiod fixed by the angle. -/
theorem dyadic_finite_test (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u x) : periodicFiber x ⊆ collisionSet 0 n := by
  obtain ⟨α,β,m,w,e,f,h,ho⟩ := dyadic_grid_exists hu hn hd hl
  have hc := tip_member hu hl
  have hx := mem_periodic hc
  have hs := (periodic_connected hc).isPreconnected
  have hno := dyadic_avoids hu hn hd hl h ho
  obtain ⟨ha,hb⟩ := dyadic_orbit hu hn hd (lands_cluster hl)
  let z := (quadraticMap x)^[n+1] x
  have hz : quadraticMap x z = z := by
    change quadraticMap x ((quadraticMap x)^[n+1] x) = _
    rw [← iterate_succ_apply' (quadraticMap x)]
    simpa [collisionSet,returnSample,z] using hb
  obtain ⟨_,B,_,_⟩ := grid_sheet h hc (ho hx)
  have he := h.low
  have hef := h.order
  have hf := h.high
  have hh : z ∈ closure (zeroSector e f x (priorVertex α m x)) := by
    apply mem_closure_of_tendsto (show Lands (seriesAt x) 1 z from ha)
    filter_upwards [self_mem_nhdsWithin] with s hpos
    have hh := between_rays B (t := 0) (by linarith) (by linarith) (by linarith)
      (show 0 < s from hpos)
    rwa [show direction 0 = 1 by simp [direction]] at hh
  have hi : z ∈ zeroSector e f x (priorVertex α m x) := by
    apply (filled_sector_closure B (CyclicSectors.cycle_filled hc (n+1)) hh).resolve_left
    intro ht
    apply hno x hx (n+1)
    change z = _
    change z = _ at ht
    rw [← hz,ht]
    obtain ⟨_,_,G⟩ := return_at_mark h.wake hc (ho hx)
    simpa only [priorVertex,quadraticMap_def,neg_sq] using return_tip G.gap
  intro c hq
  have hstay (i : ℕ) : (quadraticMap c)^[i] ((quadraticMap c)^[n+1] c) ∈
      filled c ∩ zeroSector e f c (priorVertex α m c) := by
    rw [← iterate_add_apply]
    refine ⟨CyclicSectors.cycle_filled hq.1 _,?_⟩
    apply (grid_itinerary h hs (fun _ hy => hy.1) ho hno hx hq _).mp
    rw [iterate_add_apply,show (quadraticMap x)^[i] ((quadraticMap x)^[n+1] x) = z from
      IsFixedPt.iterate hz i]
    exact hi
  have heq := grid_trapping h hq.1 (ho hq) hstay
  rw [← iterate_succ_apply' (quadraticMap c)] at heq
  simpa [collisionSet,returnSample] using heq

theorem dyadic_periodic_fiber (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u x) : periodicFiber x = {x} := by
  have hm := tip_member hu hl
  have hi := dyadic_finite_test hu hn hd hl
  have hx := mem_periodic hm
  obtain ⟨_,_,he⟩ := (periodic_connected hm).isPreconnected.eqOn_const_of_mapsTo
    (collisions_finite 0 n).isDiscrete continuousOn_id (show MapsTo id (periodicFiber x)
      (collisionSet 0 n) from hi) ⟨x,hi hx⟩
  exact Subset.antisymm (fun y hy => mem_singleton_iff.mpr ((he hy).trans (he hx).symm))
    (singleton_subset_iff.mpr hx)

/-- All external approaches, and both definitions of the fiber. -/
theorem dyadic_trivial (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1) :
    ∃ x, ParameterLands u x ∧ periodicFiber x = {x} ∧ fiber x = {x} ∧
      impression u = {x} ∧ Tendsto mandelPoint (𝓝[puncturedBall] u) (𝓝 x) ∧
      ConnectedAtPoint mandelbrotSet x := by
  obtain ⟨x,hl,_⟩ := dyadic_lands hu hn hd
  have hm := tip_member hu hl
  have hp := dyadic_periodic_fiber hu hn hd hl
  have hf := (fiber_subset_periodic hm).trans hp.subset
  obtain ⟨hi,ht,_⟩ := trivial_fiber_landing hu hl hf
  exact ⟨x,hl,hp,Subset.antisymm hf (singleton_subset_iff.mpr (mem_fiber hm)),hi,ht,
    local_at_trivial_fiber hm hf⟩

end LeanLibrary.Schleicher
