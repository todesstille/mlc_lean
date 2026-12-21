module

public import LeanLibrary.ComplexDynamics.Schleicher.RationalObstruction

/-! Projecting rational landings to a periodic fiber through the angular Cantor set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.ExternalEscape
open LeanLibrary.WakeBoundary LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root
open LeanLibrary.TrappedReturn LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParameterFibers LeanLibrary.RationalLanding LeanLibrary.Tuning.CriticalRay
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents

variable {x y z u : ℂ} {U : Set ℂ} {P : Root} {α β : ℝ} {a b : ℂ} {m : ℕ} {C : Set ℂ}
variable {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}

/-- Any landing in the copy off the attachments has a Cantor address. -/
theorem copy_landing_cantor (h : P ≠ cusp) (hx : x ∈ P.locus) (ht : x ∉ tunedTips P)
    (hu : ‖u‖ = 1) (hl : ParameterLands u x) :
    u ∈ angularCantor (frame h).a (frame h).b (frame h).m := by
  by_contra hn
  have hw := (frame h).wake
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access hw
  obtain ⟨l,q,hg,hi⟩ := cantor_gap hw hu hn
  obtain ⟨e,he,hL,hR⟩ := hg.landing hw ha hh
  have hd := tip_iff_angle.mpr ⟨_,he.angle⟩
  have he' : x ≠ (P.onM e:ℂ) := by
    rintro rfl
    exact ht ((tunedTips_iff P e).mpr hd)
  exact hg.punctured h hw e hd hL hR hi hl he' x hx he'
    (mem_connectedComponentIn (show x ∈ (wakeBoundary l q (P.onM e))ᶜ from
      fun hb => hb.elim (away_from_trace (direction_norm _) (P.locus_subset hx) he')
        (away_from_trace (direction_norm _) (P.locus_subset hx) he')))

/-- The projection of a landing need only land somewhere in the
original periodic fiber. No rigidity assumption is made here. -/
theorem projection_in_fiber (h : P ≠ cusp) (e : mandelbrotSet)
    (hh : Surgery.Realizes ((quadraticMap a)^[(frame h).m+1])
      (trapped a ((frame h).m+1) U) b H)
    (ha : AccessMap (frame h).a (frame h).b (frame h).m a b H A)
    (hu : u ∈ angularCantor (frame h).a (frame h).b (frame h).m)
    (hl : ParameterLands u (P.onM e)) (hr : ParameterLands (A u) y) :
    y ∈ periodicFiber e := by
  have hy := tip_member (ha.unit hu) hr
  refine ⟨hy,fun hc => ?_⟩
  obtain ⟨Q,g,he,hn,ho⟩ := (periodic_iff e.2 hy).mp hc
  exact ho ((tune_side h g e).symm.trans
    (projected_side h g hh ha hu hl hr (mt (onM_root_iff P Q e).mp he) hn))

theorem project_rational (ha : AccessMap α β m a b H A)
    (hu : u ∈ angularCantor α β m) (t : ℚ) (he : direction (t:ℝ) = u) :
    ∃ r : ℚ, direction (r:ℝ) = A u := by
  obtain ⟨i,n,hn,hp⟩ := direction_repeats
    (rational_order t (rational_multiple t) (direction_integer t.num))
  rw [he] at hp
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hp' : periodicDirection p (squareIter i u) := by
    refine ⟨by simp [squareIter,norm_pow,cantor_unit hu],?_⟩
    rwa [square_comp,eq_comm] at hp
  have he' : periodicDirection p (squareIter i (A u)) := by
    refine ⟨by simp [squareIter,norm_pow,ha.unit hu],?_⟩
    rw [← square_comp,← ha.iterate hu,← ha.iterate hu,mul_add,Nat.succ_mul m i,
      add_comm (m*i) i,add_assoc,square_comp,square_comp i (m*i),add_comm (m*i),square_comp]
    rw [(periodic_multiple hp' (dvd_mul_left _ _)).2]
  exact rational_direction (ha.unit hu) (by omega : 0 < p) he'

theorem root_hit (P : Root) (hx : P.point ∈ C) : RationalHit C := by
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray P.parabolic
  obtain ⟨r,rfl⟩ := periodic_rational (show u ∈ parameterAccess P.point from
    ⟨hl,P.time,P.positive,hu.1⟩)
  exact ⟨_,hx,r,hl⟩

theorem tip_hit (hx : x ∈ attachmentTips) (hi : x ∈ C) : RationalHit C := by
  obtain ⟨u,hu,⟨j,hj⟩,hl⟩ := tip_iff_angle.mp hx
  obtain ⟨r,rfl⟩ := rational_direction hu (show 0 < 1 by decide)
    (show periodicDirection 1 (squareIter j u) by rw [hj]; exact ⟨norm_one,by simp [squareIter]⟩)
  exact ⟨_,hi,r,hl⟩

/-- The intermediary cannot be a root. This is the restriction
needed for composing two inseparability statements. -/
theorem periodic_through (hx : x ∈ mandelbrotSet) (hy : y ∈ periodicFiber x)
    (hn : ∀ Q : Root, y ≠ Q.point) (hz : z ∈ periodicFiber y) : z ∈ periodicFiber x := by
  refine ⟨hz.1,fun hc => ?_⟩
  obtain ⟨Q,g,hx',hz',ho⟩ := (periodic_iff hx hz.1).mp hc
  have he : x ∈ side g ↔ y ∈ side g := by
    by_contra ht
    exact hy.2 ((periodic_iff hx hy.1).mpr ⟨Q,g,hx',hn Q,ht⟩)
  exact hz.2 ((periodic_iff hy.1 hz.1).mpr ⟨Q,g,hn Q,hz',fun ht => ho (he.trans ht)⟩)

theorem noncusp_of_no_hit (hx : x ∈ mandelbrotSet) (hn : ¬ RationalHit (periodicFiber x)) :
    x ≠ 1/4 := fun h => hn (root_hit cusp (by rw [← show x = cusp.point from h]; exact mem_periodic hx))

/-- A rational access anywhere in the tuned periodic fiber gives
one in the original periodic fiber, with no exclusion on the basepoint. -/
theorem rational_hit_before (P : Root) (d : mandelbrotSet)
    (hhit : RationalHit (periodicFiber (P.onM d))) : RationalHit (periodicFiber d) := by
  by_cases h : P = cusp
  · rwa [h,onM_unit,id_eq] at hhit
  by_contra hn
  have ho := noncusp_of_no_hit d.2 hn
  rw [noncusp_transport P d ho] at hhit
  obtain ⟨_,⟨e,he,rfl⟩,t,hl⟩ := hhit
  have ht := mt (tunedTips_iff P e).mp (fun hi => hn (tip_hit hi he))
  have hi : (P.onM e:ℂ) ∈ P.locus := by rw [← P.range_onM]; exact ⟨e,rfl⟩
  have hu := copy_landing_cantor h hi ht (direction_norm _) hl
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access (frame h).wake
  obtain ⟨r,hr⟩ := project_rational ha hu t rfl
  obtain ⟨i,n,hm,hp⟩ := direction_repeats
    (rational_order r (rational_multiple r) (direction_integer r.num))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  obtain ⟨z,hz,_⟩ := rational_parameter_landing (direction_norm _) (show 0 < p by omega) hp.symm
  have hs := projection_in_fiber h e hh ha hu hl (hr ▸ hz)
  exact hn ⟨_,periodic_through d.2 he (fun Q hQ => hn (root_hit Q (hQ ▸ he))) hs,r,hz⟩

/-- Exact transport of the full rational fiber, including the case
where it is not known to be trivial. The hypothesis only refers to
the initial parameter and is stable under every further tuning. -/
theorem rational_transport (P : Root) (d : mandelbrotSet)
    (hn : ¬ RationalHit (periodicFiber d)) :
    fiber (P.onM d) = {z | ∃ e : mandelbrotSet, (e:ℂ) ∈ fiber d ∧ (P.onM e:ℂ) = z} := by
  have ho := noncusp_of_no_hit d.2 hn
  rw [rational_eq_periodic (P.onM d).2 (mt (rational_hit_before P d) hn),
    rational_eq_periodic d.2 hn,noncusp_transport P d ho]

theorem trivial_rational_iff (P : Root) (d : mandelbrotSet)
    (hn : ¬ RationalHit (periodicFiber d)) :
    fiber (P.onM d) ⊆ {(P.onM d:ℂ)} ↔ fiber d ⊆ {(d:ℂ)} := by
  rw [rational_eq_periodic (P.onM d).2 (mt (rational_hit_before P d) hn),
    rational_eq_periodic d.2 hn]
  exact periodic_singleton_iff P d

end LeanLibrary.Schleicher
