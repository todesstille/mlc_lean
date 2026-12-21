module

public import LeanLibrary.ComplexDynamics.Schleicher.DyadicTail

/-! A single periodic parameter pair separates a dyadic tip
from the entire marked copy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait LeanLibrary.RationalAttachments
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector p B' θ roots i}
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeComponents
open LeanLibrary.RayPersistence

open LeanLibrary.OutsideGap LeanLibrary.FarAsymptotic LeanLibrary.AngleItinerary
open LeanLibrary.SectorProbe LeanLibrary.ExteriorSector LeanLibrary.OrientedSectors
open LeanLibrary.PeriodicDirections
variable {t s A B'₀ l r' δ' : ℝ} {g : ℂ → ℂ}
open LeanLibrary.WindowPullback LeanLibrary.WindowFrontier LeanLibrary.ExternalApproximants
variable {j k : ℕ} {e f q : ℝ}

theorem dyadic_off_cantor (hw : WakeData α β m w) (hd : squareIter n u = 1) :
    u ∉ angularCantor α β m := by
  intro hi
  obtain ⟨l,hl,he⟩ := orbit_in_arc hw hi n
  apply zero_off_arc hw hl
  rw [← he,iter_squareIter,Nat.succ_mul,add_comm,square_comp,hd]
  simp [squareIter]

theorem in_wake_angle (hw : WakeData α β m w) (hu : ‖u‖ = 1)
    (hl : ParameterLands u x) (hi : x ∈ openWake α β w) : u ∈ gapArc α β := by
  obtain ⟨_,_,_,hg,hc⟩ := hw.witness
  obtain ⟨l,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
    (hl.eventually ((wake_open hw).mem_nhds hi))).exists
  change parameterRay u l ∈ openWake α β w at ht'
  rw [wake_identification hg hc hw.left hw.right] at ht'
  simpa only [phase_value hu ht] using
    (exterior_window_iff hg hc (parameter_ray_coord hu ht).1).mp ht'

/-- The gap and just one of its endpoints suffice. The closed copy
cannot meet the boundary of the wake or lie on the inside. -/
theorem wake_misses_copy (hw : WakeData α β m w) (hg : WakeData s t n r)
    (ha : gapArc s t ⊆ (angularCantor α β m)ᶜ)
    (hb : direction s ∉ angularCantor α β m) :
    ∀ x ∈ returnLocus α β m w, x ≠ r ∧ x ∉ openWake s t r := by
  have hn : r ∉ returnLocus α β m w := fun hr => hb (parabolic_cantor hw hr
    (by rw [root_access hg]; exact Or.inl rfl))
  have hk := (return_locus_compact hw).2
  have hc : returnLocus α β m w ⊆ mandelbrotSet := fun _ h => (hk.1 h).1
  have hm : ∀ x ∈ returnLocus α β m w, x ≠ r := fun _ hx he => hn (he ▸ hx)
  intro x hx
  refine ⟨hm x hx,fun hi => ?_⟩
  have h₀ : w ∈ connectedComponentIn (wakeBoundary s t r)ᶜ x :=
    (return_connected hw).isPreconnected.subset_connectedComponentIn hx
      (fun z hz => off_wall hg (hc hz) (hm z hz)) hk.2
  have hh := ((component_test hg (hc hx) (hc hk.2) (hm x hx) (hm w hk.2)).mp h₀).mp hi
  exact ha (in_wake_angle hg (direction_norm _) hw.left hh)
    (parabolic_cantor hw hk.2 (by rw [root_access hw]; exact Or.inl rfl))

/-- Uniform in the point of the copy. -/
theorem isolate_dyadic (hw : WakeData α β m w) (hu : ‖u‖ = 1)
    (hn : u ≠ 1) (hd : squareIter n u = 1) :
    ∃ (Q : Root) (g : Q ≠ cusp), u ∈ gapArc (frame g).a (frame g).b ∧
      ∀ x ∈ returnLocus α β m w, x ≠ Q.point ∧ x ∉ side g := by
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  have he : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  obtain ⟨Q,g,hi,ha,hb,_⟩ := dyadic_wake ⟨he,ht.2⟩ hd
    (cantor_compact α β m).isClosed.isOpen_compl (dyadic_off_cantor hw hd)
  exact ⟨Q,g,hi,wake_misses_copy hw (frame g).wake ha hb⟩

open LeanLibrary.ClosedRay LeanLibrary.SectorDoubling

/-- At a nondividing repelling fixed point the only possible
dynamical access has angle zero. -/
theorem nondividing_angle (hd : d ∈ mandelbrotSet) (hx : IsFixedPt (quadraticMap d) x)
    (hn : x ≠ 0) (hc : IsPreconnected (filled d \ {x})) (hl : RayEnd d (seriesAt d) u x) :
    u = 1 := by
  refine DividingFixedPoint.one_direction.2 _ hl.unit ?_
  have hr := ray_after hl hd 1
  rw [(hx.iterate 1).eq,show squareIter 1 u = u^2 by simp [squareIter]] at hr
  by_contra he
  obtain ⟨s,_,hs⟩ := normalized_direction hl.unit
  obtain ⟨l,_,hl'⟩ := normalized_direction hr.unit
  obtain ⟨t,ht,ht'⟩ := lift_angle l s
  have he' := ht'.trans hl'
  have hst : s < t := ht.1.lt_of_ne (by rintro rfl; exact he (he'.symm.trans hs))
  exact landing_pair_divides (g := seriesAt d)
    ⟨hd,fun j => by rw [(hx.iterate j).eq]; exact hn,hn,hs.symm ▸ hl,he'.symm ▸ hr⟩ hst ht.2 hc

theorem integral_not_root (hi : IsIntegral ℤ d) (Q : Root) : d ≠ Q.point := by
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray Q.parabolic
  intro he
  exact exclude_periodic hi Q.positive hu.1 (he.symm ▸ hl)

theorem contact_angle (hd : d ∈ mandelbrotSet) (hc : d ∈ contactParameters)
    (ho : d ∉ closure mainCardioid) :
    IsIntegral ℤ d ∧ ∃ u, ‖u‖ = 1 ∧ u ≠ 1 ∧ ParameterLands u d ∧ ∃ i, squareIter i u = 1 := by
  rcases hc with h|⟨b,hb,hc,j,hj⟩
  · apply (ho _).elim
    rw [show d = 1/4 from h,← closed_cardioid_image]
    exact ⟨1,by simp [BoundaryExtension.closedDisk],at_cusp⟩
  have hr : 1 < ‖2*b‖ := by
    by_contra! h
    apply ho
    rw [← closed_cardioid_image]
    refine ⟨2*b,by simpa [BoundaryExtension.closedDisk] using h,?_⟩
    change b^2+d = b at hb
    unfold cardioidParam
    linear_combination -hb
  have hn : b ≠ 0 := by rintro rfl; norm_num at hr
  have hi : IsIntegral ℤ d := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X d) (show j+1 < j+1+1 by omega)
    (by rw [iterate_succ_apply',hj]; exact hb)
  have hp : IsPeriodicPt (quadraticMap d) 1 ((quadraticMap d)^[j+1] d) := by
    rw [hj]; exact hb.isPeriodicPt _
  have hv : 1 < ‖value 1 (d,(quadraticMap d)^[j+1] d)‖ := by
    simpa [value,hj,deriv_quadraticMap] using hr
  obtain ⟨_,_,u,hu,_,hl⟩ := accessible hd one_pos hp hv
  have hh := ray_after (show RayEnd d (seriesAt d) u d from ⟨chosen_chart hd,hu,hl⟩) hd (j+1)
  rw [hj] at hh
  have he := nondividing_angle hd hb hn hc.isPreconnected hh
  have ha := critical_parameter hd hu hl one_pos (i := j+1) (by rw [square_succ,he,one_pow])
  refine ⟨hi,u,hu,?_,ha,j+1,he⟩
  rintro rfl
  exact exclude_periodic hi one_pos DividingFixedPoint.one_direction.1 ha

/-- The nonroot part of any one copy already suffices. -/
theorem copy_contact_free (hw : WakeData α β m w) (hx : x ∈ returnLocus α β m w)
    (hne : x ≠ w) : Disjoint (periodicFiber x) contactParameters := by
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  have hp : P ≠ cusp := (Root.nontrivial (P := P)).mp (wake_long hw)
  have hk : x ∈ P.locus := by rwa [P.locus_eq hw]
  have hm := P.locus_subset hk
  have hs : x ∈ side hp := by
    rw [← P.range_onM] at hk
    obtain ⟨a,rfl⟩ := hk
    exact on_side hp a hne
  refine disjoint_left.mpr fun d hd hc => ?_
  have hcut := mt (periodic_iff hm hd.1).mpr hd.2
  have hn : d ≠ P.point := by
    rcases hc with h|⟨b,hb,_,j,hj⟩
    · exact (show d = 1/4 from h).symm ▸ (nontrivial_root P.parabolic (wake_long hw)).symm
    · apply integral_not_root
      exact integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
        (Polynomial.aeval_X d) (show j+1 < j+1+1 by omega)
        (by rw [iterate_succ_apply',hj]; exact hb)
  have ho : d ∈ side hp := by
    by_contra ht
    exact hcut ⟨P,hp,hne,hn,fun he => ht (he.mp hs)⟩
  obtain ⟨hi,u,hu,hu',hl,n,he⟩ := contact_angle hd.1 hc
    (fun h => wake_misses_cardioid (frame hp).wake h ho)
  obtain ⟨Q,g,ha,hb⟩ := isolate_dyadic hw hu hu' he
  have ht := gap_lands_in_wake (frame g).wake hd.1 hl ha
  rw [wake_formula (frame g).wake] at ht
  have hq := integral_not_root hi Q
  exact hcut ⟨Q,g,(hb x hx).1,hq,fun h => (hb x hx).2 (h.mpr (ht.resolve_left hq).2)⟩

theorem deep_contact_free (hx : DeepReturns x) :
    Disjoint (periodicFiber x) contactParameters := by
  obtain ⟨_,_,_,_,hw,_,hi,he⟩ := deep_nonroot hx 0
  exact copy_contact_free hw hi he

theorem deep_transport (P : Root) (x : mandelbrotSet) (hx : DeepReturns x) :
    periodicFiber (P.onM x) =
      {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ periodicFiber x ∧ (P.onM y:ℂ) = z} :=
  fiber_transport P x (deep_contact_free hx)

/-- Both equalities hold even for a nondegenerate intersection. -/
theorem satellite_fibers (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j) :
    periodicFiber x = (⋂ j, levelLocus S j) ∧ fiber x = (⋂ j, levelLocus S j) := by
  have hh : ∃ᶠ i in atTop, Disjoint (periodicFiber (levelMap S i x)) contactParameters :=
    Eventually.frequently (Eventually.of_forall fun i => deep_contact_free (tail_deep h hx i))
  exact ⟨(tower_fiber_criterion h hx).mpr hh,tower_fiber_eq h hx hh⟩

theorem satellite_trivial_iff (h : SatelliteChain p B' θ roots)
    (hx : ∀ j, x ∈ levelLocus S j) :
    fiber x = {x} ↔ Tendsto (fun j => diam (levelLocus S j)) atTop (𝓝 0) := by
  have hh := central_singleton_iff h S
  simp only [central_eq_level] at hh
  rw [(satellite_fibers h hx).2,← hh]
  exact ⟨fun he => he.symm ▸ subsingleton_singleton,
    fun hs => hs.eq_singleton_of_mem (mem_iInter.mpr hx)⟩

end LeanLibrary.Schleicher
