module

public import LeanLibrary.ComplexDynamics.Schleicher.CriticalKneading

/-! Nested wakes around the tuned critical value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.ParabolicRoots LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.ParameterFibers LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.Tuning.CriticalRay LeanLibrary.SatelliteSimplicity
open LeanLibrary.OrientedSectors LeanLibrary.ExteriorSector LeanLibrary.PeriodicDirections
open LeanLibrary.RayPersistence LeanLibrary.ClosedRay LeanLibrary.FreePeriodicReturn
open LeanLibrary.SectorComponents LeanLibrary.SectorFrontier LeanLibrary.TowerCriticalVisits
open LeanLibrary.MilnorUniformization

variable {P Q : Root} {c : ℂ}

/-- Strictly nested parameter cuts, with the return periods ordered. -/
theorem nested_tip_cuts (h : P ≠ cusp) (d : mandelbrotSet) (hd : (d:ℂ) ∈ dyadicTips) :
    ∃ (Q : Root) (g : Q ≠ cusp) (R : Root) (k : R ≠ cusp),
      P.time < Q.time ∧ Q.time < R.time ∧ Q.point ∈ side h ∧ R.point ∈ side g ∧
      (P.onM d:ℂ) ∈ side g ∧ (P.onM d:ℂ) ∈ side k := by
  obtain ⟨u,hu,hn,⟨n,he⟩,hl⟩ := hd
  obtain ⟨Q,g,hg,_⟩ := dyadic_small_wake hu hn he hl isOpen_univ
    (mem_univ _) isOpen_univ (mem_univ _)
  let A := ⋃ i ∈ Icc 1 Q.time, (↑(directions i) : Set ℂ)
  have ha : A.Finite := (finite_Icc _ _).biUnion fun i _ => (directions i).finite_toSet
  have hn' : u ∉ A := by
    intro ht
    obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp ht
    have hp := (mem_directions hi.1).mp ht
    have hq := (periodic_multiple hp (Nat.dvd_mul_right i n)).2
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n hi.1)
    rw [hj,square_comp,he] at hq
    exact hn (by simpa [squareIter] using hq.symm)
  obtain ⟨R,k,hk,hR,_,ha',_⟩ := dyadic_small_wake hu hn he hl (wake_open (frame g).wake)
    hg ha.isClosed.isOpen_compl hn'
  have ht : Q.time < R.time := by
    by_contra! hle
    apply ha'
    refine mem_iUnion₂.mpr ⟨R.time,⟨R.positive,hle⟩,(mem_directions R.positive).mpr ?_⟩
    rw [← (frame k).length]
    exact period_of_return (root_portrait (frame k).wake).2.choose_spec.leftReturn
  have hne : R ≠ Q := fun e => ht.ne (congrArg Root.time e.symm)
  refine ⟨P.tune Q,nonunit_tune h Q,P.tune R,nonunit_tune h R,?_,?_,?_,
    (root_side_tune h g hne).mpr (hR (by rw [wake_formula (frame k).wake]; exact Or.inl rfl)),
    (tune_side h g d).mpr hg,(tune_side h k d).mpr hk⟩
  · rw [tune_time]
    exact lt_mul_of_one_lt_right P.positive (Root.nontrivial.mpr g)
  · rw [tune_time,tune_time]
    exact Nat.mul_lt_mul_of_pos_left ht P.positive
  have hm := isClosed_mandelbrotSet.frontier_subset (root_enters_frontier Q.parabolic)
  rw [← Root.onM_root P Q hm]
  apply on_side h
  rw [Root.onM_root P Q hm]
  exact fun e => g (P.left_cancel (show P.tune Q = P.tune cusp by
    rw [tune_cusp]; exact point_injective e))

def vertex (h : P ≠ cusp) (c : ℂ) := wakeMark (frame h).a c

def criticalSector (h : P ≠ cusp) (c : ℂ) :=
  characteristicSector (seriesAt c) (vertex h c) (frame h).a (frame h).b

theorem vertex_gap (h : P ≠ cusp) (hc : c ∈ mandelbrotSet) (hs : c ∈ side h) :
    CharacteristicGap c (seriesAt c) (vertex h c) (frame h).a (frame h).b (frame h).m := by
  obtain ⟨_,_,G⟩ := return_at_mark (frame h).wake hc hs
  exact G.gap

/-- All shifts of an earlier mark avoid a mark with a larger ray period.
We compare periods of accesses, not least periods of points. -/
theorem vertex_distinct (h : P ≠ cusp) (g : Q ≠ cusp) (hc : c ∈ mandelbrotSet)
    (hs : c ∈ side h) (ht : c ∈ side g) (hp : P.time < Q.time) (j : ℕ) :
    (quadraticMap c)^[j] (vertex h c) ≠ vertex g c := by
  have ha := vertex_gap h hc hs
  have hb := vertex_gap g hc ht
  have hl := ray_after ha.landing.left hc j
  intro he
  rw [he] at hl
  have hw := (iterated_direction (period_of_return ha.leftReturn) j).2
  have hh := periodic_access_return hc hb.landing.orbit hl hb.landing.left hw
    (Nat.succ_pos _) (period_of_return hb.leftReturn).2
  rw [← (frame h).length,← (frame g).length] at hp
  exact hb.first _ (Nat.succ_pos _) (by omega) ((angle_power _ _).trans hh)

theorem vertex_inside (h : P ≠ cusp) (g : Q ≠ cusp) (hc : c ∈ mandelbrotSet)
    (hs : c ∈ side h) (ht : c ∈ side g) (hp : P.time < Q.time) (hr : Q.point ∈ side h) :
    vertex g c ∈ criticalSector h c := by
  have ha := vertex_gap h hc hs
  have hb := vertex_gap g hc ht
  have hu := in_wake_angle (frame h).wake (direction_norm _) (frame g).wake.left hr
  have hv := hb.landing.left
  have hh : vertex g c ∈ closure (criticalSector h c) := by
    apply mem_closure_of_tendsto hv.landing
    obtain ⟨t,hl,he⟩ := hu
    filter_upwards [self_mem_nhdsWithin] with s hpos
    rw [← he]
    exact between_rays ha.landing hl.1 hl.2 ha.upper hpos
  exact (filled_sector_closure ha.landing (end_inside hv) hh).resolve_left
    (vertex_distinct h g hc hs ht hp 0).symm

theorem vertex_outside (h : P ≠ cusp) (g : Q ≠ cusp) (hc : c ∈ mandelbrotSet)
    (hs : c ∈ side h) (ht : c ∈ side g) (hp : P.time < Q.time) (hr : Q.point ∈ side h)
    (j : ℕ) : (quadraticMap c)^[j] (vertex h c) ∉ criticalSector g c := by
  have ha := vertex_gap h hc hs
  have hb := vertex_gap g hc ht
  have hv := ray_after ha.landing.left hc j
  have hn : squareIter j (direction (frame h).a) ∉ gapArc (frame g).a (frame g).b := by
    intro hi
    have hu := nested_gap (frame h).wake (frame g).wake hr hi
    have hz := cut_directions (frame h).wake
    exact (gap_excludes ha hu).2 (angle_iterate hz.1.system hz.2.1 j)
  intro hi
  obtain ⟨s,hpos,hm⟩ := (eventually_mem_nhdsWithin.and
    (hv.landing.eventually ((sector_is_open hb.landing).mem_nhds hi))).exists
  obtain ⟨t,ht',he⟩ := normalized_direction hv.unit
  obtain ⟨q,hq,he'⟩ := lift_angle t (frame g).b
  have he'' := he'.trans he
  have hq' : q ≤ (frame g).a+1 := by
    by_contra! h
    exact hn ⟨q-1,⟨by linarith,by linarith [hq.2]⟩,
      (by simpa [sub_eq_add_neg] using (direction_periodic q (-1)).trans he'')⟩
  have ne (r : ℝ) (hr' : landsAt c (direction r) (vertex g c)) :
      direction r ≠ squareIter j (direction (frame h).a) :=
    fun e => vertex_distinct h g hc hs ht hp j (landing_unique hv.landing (e ▸ hr'))
  have hl := hq.1.lt_of_ne (by rintro h'; exact ne _ hb.landing.right.landing (h'.symm ▸ he''))
  have hr' := hq'.lt_of_ne (by
    intro h'
    rw [h',show (frame g).a+1 = (frame g).a+↑(1:ℤ) by norm_num,direction_periodic] at he''
    exact ne _ hb.landing.left.landing he'')
  apply disjoint_left.mp (sector_disjoint _ _ _ _) hm
  rw [← he'']
  exact beyond_rays hb.landing hb.lower hl hr' hpos

end LeanLibrary.Schleicher
