module

public import LeanLibrary.ComplexDynamics.Schleicher.DyadicFiber

/-! The periodic fiber of the cusp and all noncontact periodic fibers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.WakePeriods LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParabolicRoots LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting
open LeanLibrary.GapParameters LeanLibrary.ParabolicAccessPeriod LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.TowerCriticalVisits
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicParameterLanding
open LeanLibrary.ExternalApproximants LeanLibrary.SectorDoubling LeanLibrary.PrimaryArc
open LeanLibrary.MinimumArc LeanLibrary.FullPrimaryPortrait LeanLibrary.PrimaryRayPeriod
open LeanLibrary.FixedRayCycle LeanLibrary.DividingFixedPoint

variable {x y z u v : ℂ}
variable {P Q : Root} {a b c w : ℂ} {m : ℕ}
variable {t A : ℝ} {g : ℂ → ℂ}
variable {j : ℕ}

theorem exterior_repels (ho : c ∉ closure mainCardioid) (he : quadraticMap c x = x) :
    1 < ‖deriv (quadraticMap c) x‖ := by
  by_contra! h
  rw [deriv_quadraticMap] at h
  apply ho
  rw [← closed_cardioid_image]
  refine ⟨2*x,by simpa [BoundaryExtension.closedDisk] using h,?_⟩
  change x^2+c = x at he
  unfold cardioidParam
  linear_combination -he

/-- Every parameter outside the closed main cardioid is on the
strict wake side of some periodic ray pair, even at a root. -/
theorem exterior_primary_wake (hc : c ∈ mandelbrotSet) (ho : c ∉ closure mainCardioid) :
    ∃ (Q : Root) (g : Q ≠ cusp), c ∈ side g ∧ Q.point ∈ closure mainCardioid := by
  obtain ⟨b,hb,hb'⟩ := zero_angle_fixed hc DividingFixedPoint.one_direction.1
  obtain ⟨hx,hne⟩ := DividingFixedPoint.other_fixed hb' (exterior_repels ho hb')
  let x := 1-b
  have hr := exterior_repels ho hx
  have hg := chosen_chart hc
  obtain ⟨u,_|m,hp,hu,hl,he⟩ := repelling_fixed_access hg hc hx hr
  · omega
  have hd := not_one_ray hb hl hne hu.1.1 DividingFixedPoint.one_direction.2
  let S := allAccess (seriesAt c) x
  have hs : S.Finite := by unfold S x; rw [he]; exact orbit_finite (m+1) u
  have hi : u ∈ S := ⟨hu.1.1,hl⟩
  have hf : MapsTo (fun z => z^2) S S := access_forward hc hg hx
  obtain ⟨a,t,h⟩ := minimum_arc hs ⟨_,hi,_,hf hi,hd⟩ (fun _ hz => hz.1)
  have he' {z : ℂ} (hz : z ∈ S) : exactDirection (m+1) z := by
    change z ∈ allAccess (seriesAt c) (1-b) at hz
    rw [he] at hz
    obtain ⟨j,hj,rfl⟩ := hz
    exact exact_under_shift hp hu hj
  have hf' (v : ℂ) (hv : v ∈ S) (j : ℕ) : squareIter j v ∈ S := by
    induction j with
    | zero => simpa [squareIter] using hv
    | succ i ih => rw [square_succ]; exact hf ih
  have hn := nonzero_repeller hr
  have ha := he' h.left
  have ht := he' h.right
  have hh : LandingPair c (seriesAt c) x (direction a) (direction t) :=
    ⟨hc,fun j => by rw [show (quadraticMap c)^[j] x = x from IsFixedPt.iterate hx j]; exact hn,
      hn,⟨hg,h.left.1,h.left.2⟩,⟨hg,h.right.1,h.right.2⟩⟩
  have hk : CharacteristicGap c (seriesAt c) x a t m :=
    ⟨hh,h.lower,h.upper,(angle_power _ _).trans ha.1.2,(angle_power _ _).trans ht.1.2,
      PeriodicSpacing.period_first ha,fun i _ => minimum_avoids h hf' i,minimum_previous h hf' m⟩
  have hex := PrimaryWake.fixed_expanding hp hx hr
  obtain ⟨w,hw,_⟩ := wake_exists hk hex
  let Q : Root := ⟨w,m+1,(root_portrait hw).1⟩
  have g : Q ≠ cusp := Root.nontrivial.mp (wake_long hw)
  have hi' := (marked_wake_iff hw hc).mpr ⟨x,hh.left.landing,hh.right.landing,hex⟩
  refine ⟨Q,g,?_,?_⟩
  · unfold side
    rw [same_wake (frame g).wake hw]
    exact hi'
  obtain ⟨hr',z,hz⟩ := root_portrait hw
  obtain ⟨y,hy,ht⟩ :=
    (PeriodicParameterLanding.landing_parabolic hp (period_of_return hz.leftReturn) hw.left).2.1
  have hu' : UnitTime w z (m+1) := by
    rw [← landing_unique hy hz.landing.left.landing]
    exact ht
  have hm := ((exact_on_open hr' hu' rfl hz hw).2 c hi').1
  obtain ⟨_,_,G⟩ := return_at_mark hw hc hi'
  have heq : wakeMark a c = x := landing_unique G.gap.landing.left.landing hh.left.landing
  rw [heq,show minimalPeriod (quadraticMap c) x = 1 from fixed_minimal hx] at hm
  have hfix := minimalPeriod_eq_one_iff_isFixedPt.mp hm.symm
  by_contra hn'
  have hh' := PrimaryWake.fixed_expanding hp hfix.eq (exterior_repels hn' hfix.eq)
  have ha' : deriv ((quadraticMap w)^[m+1]) z = 1 := hu'.2.2
  rw [ha',norm_one] at hh'
  exact lt_irrefl _ hh'

theorem exterior_wake (hc : c ∈ mandelbrotSet) (ho : c ∉ closure mainCardioid) :
    ∃ (Q : Root) (g : Q ≠ cusp), c ∈ side g := by
  obtain ⟨Q,g,hs,_⟩ := exterior_primary_wake hc ho
  exact ⟨Q,g,hs⟩

/-- For periodic pairs the whole closed main cardioid is invisible
from the cusp. Full rational lines also allow interior connectors. -/
theorem cusp_periodic_fiber : periodicFiber (1/4) = closure mainCardioid := by
  have hh : (1/4:ℂ) ∈ closure mainCardioid := by
    rw [← closed_cardioid_image]
    exact ⟨1,by simp [BoundaryExtension.closedDisk],at_cusp⟩
  ext c
  constructor
  · intro hc
    by_contra ho
    obtain ⟨Q,g,hs⟩ := exterior_wake hc.1 ho
    have hn := nontrivial_root Q.parabolic (Root.nontrivial.mpr g)
    exact hc.2 ((periodic_iff cusp_parameter hc.1).mpr
      ⟨Q,g,hn.symm,fun he => tip_outside g (he ▸ hs),
        fun h => wake_misses_cardioid (frame g).wake hh (h.mpr hs)⟩)
  intro hc
  have hm := closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet hc
  refine ⟨hm,fun h => ?_⟩
  obtain ⟨Q,g,_,_,he⟩ := (periodic_iff cusp_parameter hm).mp h
  exact he (iff_of_false (wake_misses_cardioid (frame g).wake hh)
    (wake_misses_cardioid (frame g).wake hc))

theorem periodic_same_side (hx : x ∈ mandelbrotSet) (hy : y ∈ periodicFiber x) :
    x ∈ periodicFiber y := by
  refine ⟨hx,fun h => hy.2 ((periodic_iff hx hy.1).mpr ?_)⟩
  obtain ⟨Q,g,ha,hb,hn⟩ := (periodic_iff hy.1 hx).mp h
  exact ⟨Q,g,hb,ha,fun he => hn he.symm⟩

/-- A contact in the periodic fiber outside the closed main cardioid
has to be the original point. There is no assumption of small copies. -/
theorem exterior_contact (hx : x ∈ mandelbrotSet) (ho : x ∉ closure mainCardioid)
    (hy : y ∈ periodicFiber x) (hb : y ∈ contactParameters) : x = y := by
  have hc : y ∉ closure mainCardioid := by
    obtain ⟨Q,g,hs⟩ := exterior_wake hx ho
    have hn : y ≠ Q.point := by
      rcases hb with hh|⟨b,hb,_,j,hj⟩
      · exact (show y = 1/4 from hh).symm ▸ (nontrivial_root Q.parabolic (Root.nontrivial.mpr g)).symm
      exact integral_not_root (integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
        (Polynomial.aeval_X _) (show j+1 < j+1+1 by omega)
        (by rw [iterate_succ_apply',hj]; exact hb)) Q
    intro he
    exact hy.2 ((periodic_iff hx hy.1).mpr
      ⟨Q,g,fun h => tip_outside g (h ▸ hs),hn,fun h =>
        wake_misses_cardioid (frame g).wake he (h.mp hs)⟩)
  obtain ⟨_,u,hu,hn,hl,_,hd⟩ := contact_angle hy.1 hb hc
  exact mem_singleton_iff.mp ((dyadic_periodic_fiber hu hn hd hl).subset (periodic_same_side hx hy))

theorem exterior_transport (P : Root) (x : mandelbrotSet) (ho : (x:ℂ) ∉ closure mainCardioid)
    (hn : (x:ℂ) ∉ contactParameters) :
    periodicFiber (P.onM x) =
      {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ periodicFiber x ∧ (P.onM y:ℂ) = z} := by
  apply fiber_transport
  exact disjoint_left.mpr fun _ hy hb => hn ((exterior_contact x.2 ho hy hb).symm ▸ hb)

end LeanLibrary.Schleicher
