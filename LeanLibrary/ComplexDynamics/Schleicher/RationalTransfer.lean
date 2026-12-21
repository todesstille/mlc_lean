module

public import LeanLibrary.ComplexDynamics.Schleicher.ProjectionFiber

/-! The presence of rational landings in the periodic fiber is invariant under tuning. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.MarkedWake
open LeanLibrary.ParabolicRoots LeanLibrary.Tuning.Root LeanLibrary.TrappedReturn
open LeanLibrary.RayExceptions LeanLibrary.RationalLanding LeanLibrary.Tuning.CriticalRay
open LeanLibrary.HyperbolicComponents

variable {z u : ℂ} {U : Set ℂ} {P : Root} {α β : ℝ} {a b w : ℂ} {m : ℕ} {H : ℂ ≃ₜ ℂ}
variable {A : ℂ → ℂ}

/-- Every rational direction has a rational lift with a parameter landing.
The parameter at which the lift lands is deliberately unspecified. -/
theorem lift_rational_landing (hw : WakeData α β m w)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H)
    (ha : AccessMap α β m a b H A) (t : ℚ) :
    ∃ (r : ℚ) (z : ℂ), direction r ∈ angularCantor α β m ∧
      A (direction r) = direction t ∧ ParameterLands (direction r) z := by
  obtain ⟨u,hu,he⟩ : ∃ u ∈ angularCantor α β m, A u = direction t := by
    by_cases hn : avoidsAnchor (direction t)
    · exact (ha.nondyadic hw hh (direction_norm _) hn).exists
    obtain ⟨k,hk⟩ := not_forall.mp hn
    obtain ⟨a,_,_,ha'⟩ := ha.dyadic hw hh (not_not.mp hk)
    exact ⟨a,show a ∈ {u ∈ angularCantor α β m | A u = direction t} by rw [ha']; simp⟩
  have hn : ¬ Injective fun i => squareIter i u := by
    intro hi
    have hn' := ha.preserves_aperiodicity hw hh hu hi
    rw [he] at hn'
    obtain ⟨i,j,hij,he'⟩ := direction_repeats
      (rational_order t (rational_multiple t) (direction_integer t.num))
    exact hij.ne (hn' he')
  obtain ⟨i,j,hi,hij⟩ := not_injective_iff.mp hn
  obtain ⟨i,n,hil,hep⟩ : ∃ i n, i < n ∧ squareIter i u = squareIter n u := by
    exact (lt_or_gt_of_ne hij).elim (fun h => ⟨i,j,h,hi⟩) (fun h => ⟨j,i,h,hi.symm⟩)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hil.le
  have hp : 0 < p := by omega
  obtain ⟨z,hz,_⟩ := rational_parameter_landing (cantor_unit hu) hp hep.symm
  have hper : periodicDirection p (squareIter i u) := by
    refine ⟨by simp [squareIter,norm_pow,cantor_unit hu],?_⟩
    rwa [square_comp,eq_comm] at hep
  obtain ⟨r,rfl⟩ := rational_direction (cantor_unit hu) hp hper
  exact ⟨r,z,hu,he,hz⟩

private theorem representative (h : P ≠ cusp)
    (hu : u ∈ angularCantor (frame h).a (frame h).b (frame h).m)
    (hl : ParameterLands u z) : ∃ e : mandelbrotSet,
    z ∈ periodicFiber (P.onM e) ∧ (z ∈ P.locus → (P.onM e:ℂ) = z) := by
  by_cases hi : z ∈ P.locus
  · rw [← P.range_onM] at hi
    obtain ⟨e,rfl⟩ := hi
    exact ⟨e,mem_periodic (P.onM e).2,fun _ => rfl⟩
  obtain ⟨y,hy,hz⟩ := angular_impression (frame h).wake hu
  rw [← P.locus_eq (frame h).wake,← P.range_onM] at hy
  obtain ⟨e,rfl⟩ := hy
  exact ⟨e,fiber_subset_periodic (P.onM e).2 (fiber_symm (tip_member (cantor_unit hu) hl)
    (impression_subset_fiber (cantor_unit hu) hl hz)),fun he => (hi he).elim⟩

/-- If the original periodic fiber meets a rational landing, so does
the new one. We do not assume periodic inseparability is transitive
through a parabolic parameter. -/
theorem rational_hit_after (P : Root) (d : mandelbrotSet)
    (hhit : RationalHit (periodicFiber d)) : RationalHit (periodicFiber (P.onM d)) := by
  by_cases h : P = cusp
  · rwa [h,onM_unit,id_eq]
  have lift (e : mandelbrotSet) (he : (e:ℂ) ∈ periodicFiber d) :
      (P.onM e:ℂ) ∈ periodicFiber (P.onM d) :=
    ((periodic_inter_copy P d).symm.subset ⟨e,he,rfl⟩).1
  obtain ⟨y,hy,t,ht⟩ := hhit
  by_cases hr : ∃ R : Root, y = R.point
  · obtain ⟨R,rfl⟩ := hr
    exact root_hit (P.tune R) (by rw [← P.onM_root R hy.1]; exact lift _ hy)
  have hw := (frame h).wake
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access hw
  obtain ⟨r,z,hu,hA,hl⟩ := lift_rational_landing hw hh ha t
  obtain ⟨e,he,he'⟩ := representative h hu hl
  have hy' : y ∈ periodicFiber e := by
    refine ⟨hy.1,fun hc => ?_⟩
    obtain ⟨Q,g,heQ,hyQ,ho⟩ := (periodic_iff e.2 hy.1).mp hc
    have hn := mt (onM_root_iff P Q e).mp heQ
    have hz : z ≠ (P.tune Q).point := by
      intro hz
      have hq := isClosed_mandelbrotSet.frontier_subset (root_enters_frontier Q.parabolic)
      apply hn
      rw [← hz]
      apply he'
      rw [hz,← P.onM_root Q hq,← P.range_onM]
      exact ⟨_,rfl⟩
    have hs : (P.onM e:ℂ) ∈ side (nonunit_tune h Q) ↔ z ∈ side (nonunit_tune h Q) := by
      by_contra ht'
      exact he.2 ((periodic_iff (P.onM e).2 he.1).mpr ⟨_,_,hn,hz,ht'⟩)
    exact ho (((tune_side h g e).symm.trans hs).trans
      (projected_side h g hh ha hu hl (by rwa [hA]) hz hyQ))
  have hi := lift e (periodic_through d.2 hy (not_exists.mp hr) (periodic_same_side e.2 hy'))
  by_cases hm : ∃ R : Root, (P.onM e:ℂ) = R.point
  · obtain ⟨R,hR⟩ := hm
    exact root_hit R (hR ▸ hi)
  exact ⟨z,periodic_through (P.onM d).2 hi (not_exists.mp hm) he,r,hl⟩

theorem rational_hit_iff (P : Root) (d : mandelbrotSet) :
    RationalHit (periodicFiber (P.onM d)) ↔ RationalHit (periodicFiber d) :=
  ⟨rational_hit_before P d,rational_hit_after P d⟩

end LeanLibrary.Schleicher
