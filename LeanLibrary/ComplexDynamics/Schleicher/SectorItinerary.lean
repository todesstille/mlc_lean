module

public import LeanLibrary.ComplexDynamics.Schleicher.GridSector

/-! Continuation of the orbit itinerary across a connected set of parameters. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root LeanLibrary.OrbitCut
open LeanLibrary.CriticalVisits LeanLibrary.MovingReturnBoundary LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TowerCriticalVisits
open LeanLibrary.Tuning.CriticalRay LeanLibrary.SectorProbe LeanLibrary.ExteriorSector
open LeanLibrary.OrientedSectors LeanLibrary.SectorComponents LeanLibrary.SectorFrontier
open LeanLibrary.SectorDoubling LeanLibrary.SectorCuts LeanLibrary.SectorExterior
open LeanLibrary.CyclicSectors LeanLibrary.UniformRayEnds LeanLibrary.RayComplement
open LeanLibrary.RayAvoidance LeanLibrary.RegularRayLift LeanLibrary.ExteriorWitness

variable {x y z u v : ℂ} {B : Set ℂ}
variable {P : Root} {α β : ℝ} {a c d w : ℂ} {m : ℕ}
variable {K C : Set ℂ}
variable {t s A : ℝ}
variable {j k : ℕ} {e f : ℝ}
variable {Z : ℂ → ℂ}

private theorem ray_persists (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (ht : K ∈ 𝓝 (dynRay (seriesAt c) u 1)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, dynRay (seriesAt d) u 1 ∈ K := by
  have hm : ContinuousOn (fun d : ℂ => (d,(1:ℝ))) mandelbrotSet := by fun_prop
  have hh : MapsTo (fun d : ℂ => (d,(1:ℝ))) mandelbrotSet
      (mandelbrotSet ×ˢ Ioi (0:ℝ)) := fun _ hz => ⟨hz,one_pos⟩
  have ht' := (continuous_rayAt hu).comp hm hh
  have hh' : ContinuousWithinAt (fun d => dynRay (seriesAt d) u 1) mandelbrotSet c := by
    simpa only [Function.comp_def,rayAt] using ht' c hc
  exact hh'.tendsto ht

theorem sector_buffer (hc : c ∈ mandelbrotSet)
    (h : LandingPair c (seriesAt c) x u v) (hd : angularWidth u v s)
    (ha : UniformEnd c u x) (hb : UniformEnd c v x)
    (hz : z ∈ raySector (seriesAt c) x u v) :
    ∃ K ∈ 𝓝 z, ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y, LandingPair d (seriesAt d) y u v →
      K ⊆ raySector (seriesAt d) y u v := by
  obtain ⟨a,rfl,rfl⟩ := pair_angles h hd
  let t := a+s/2
  have hp := hd.1
  have hl := hd.2.1
  have hmid {d y : ℂ} (k : LandingPair d (seriesAt d) y (direction a) (direction (a+s))) :
      dynRay (seriesAt d) (direction t) 1 ∈ raySector (seriesAt d) y (direction a) (direction (a+s)) :=
    between_rays k (by unfold t; linarith) (by unfold t; linarith) (by linarith) one_pos
  obtain ⟨L,hL,hcL,hi,h1,h2⟩ := compact_path (sector_is_open h) (sector_domain h hd).1 hz (hmid h)
  obtain ⟨K,hK,hcK,hh,hz',ht⟩ := path_buffer (sector_is_open h) hL hcL hi h1 h2
  have hoff {y z u v : ℂ} (B : LandingPair y (seriesAt y) z u v) :
      (offPair (seriesAt y) u v z)ᶜ = endTrace y u z ∪ endTrace y v z := by
    rw [trace_pair B]; ext; simp [endTrace,or_assoc]
  have hh' : Disjoint K (endTrace c (direction a) x ∪ endTrace c (direction (a+s)) x) := by
    rw [← hoff h]
    exact disjoint_left.mpr fun _ hy hn => hn (hh hy).1
  obtain ⟨hu,hv⟩ := disjoint_union_right.mp hh'
  have hu' := RayAvoidance.ray_avoids hc h.left.unit ha K hK hu
  have hv' := RayAvoidance.ray_avoids hc h.right.unit hb K hK hv
  have hm := ray_persists hc (direction_norm t) ht
  refine ⟨K,hz',?_⟩
  filter_upwards [hu',hv',hm] with d hu hv hm
  intro y B
  refine sector_containment B hd hcK.isPreconnected ?_ ⟨_,hm,hmid B⟩
  have hh'' := disjoint_union_right.mpr ⟨hu _ B.left.landing,hv _ B.right.landing⟩
  rw [← hoff B] at hh''
  intro p hp
  by_contra hn
  exact disjoint_left.mp hh'' hp hn

private theorem keep_sector (hc : c ∈ mandelbrotSet)
    (h : LandingPair c (seriesAt c) x u v) (hd : angularWidth u v s)
    (ha : UniformEnd c u x) (hb : UniformEnd c v x)
    (hZ : ContinuousAt Z c) (hz : Z c ∈ raySector (seriesAt c) x u v) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y, LandingPair d (seriesAt d) y u v →
      Z d ∈ raySector (seriesAt d) y u v := by
  obtain ⟨K,hk,hh⟩ := sector_buffer hc h hd ha hb hz
  filter_upwards [hh,(hZ.continuousWithinAt (s:=mandelbrotSet)).tendsto hk] with d hd hz'
  exact fun y B => hd y B hz'

theorem sector_itinerary {Y : ℂ → ℂ} (hc : IsPreconnected C) (hi : C ⊆ mandelbrotSet)
    (hd : angularWidth u v s) (hZ : Continuous Z)
    (h : ∀ c ∈ C, LandingPair c (seriesAt c) (Y c) u v ∧
      UniformEnd c u (Y c) ∧ UniformEnd c v (Y c) ∧ Z c ∈ filled c ∧ Z c ≠ Y c)
    (hx : x ∈ C) (hy : y ∈ C) :
    Z x ∈ raySector (seriesAt x) (Y x) u v ↔ Z y ∈ raySector (seriesAt y) (Y y) u v := by
  let P (c : ℂ) := Z c ∈ raySector (seriesAt c) (Y c) u v
  have hnot {c : ℂ} (hz : c ∈ C) :
      ¬P c ↔ Z c ∈ raySector (seriesAt c) (Y c) v u := by
    obtain ⟨A,_,_,hm,hn⟩ := h c hz
    have hh := filled_off_pair A.left A.right hm hn
    rw [sector_split A hd] at hh
    exact ⟨fun h => hh.resolve_left h,fun he hf => disjoint_left.mp (sector_disjoint _ _ _ _) hf he⟩
  refine hc.induction₂ (fun d e => P d ↔ P e) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy
  intro c hz
  obtain ⟨A,ha,hb,_⟩ := h c hz
  by_cases hm : P c
  · have hh := keep_sector (hi hz) A hd ha hb hZ.continuousAt hm
    filter_upwards [self_mem_nhdsWithin,hh.filter_mono (nhdsWithin_mono c hi)] with d hq hu
    exact iff_of_true hm (hu _ (h d hq).1)
  have hh := keep_sector (hi hz) (reverse_data A) (width_reverse hd) hb ha
    hZ.continuousAt ((hnot hz).mp hm)
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono (nhdsWithin_mono c hi)] with d hq hu
  exact iff_of_false hm ((hnot hq).mpr (hu _ (reverse_data (h d hq).1)))

theorem grid_uniform (h : GridGap α β m w e f) (hc : c ∈ mandelbrotSet)
    (ho : c ∈ openWake α β w) :
    UniformEnd c (direction ((f-1)/2)) (priorVertex α m c) ∧
    UniformEnd c (direction (e/2)) (priorVertex α m c) := by
  obtain ⟨_,B,_,_⟩ := grid_sheet h hc ho
  obtain ⟨_,_,G⟩ := return_at_mark h.wake hc ho
  have hh : (quadraticMap c)^[1] (priorVertex α m c) = wakeMark α c := by
    simpa only [iterate_one,priorVertex,quadraticMap_def,neg_sq] using return_tip G.gap
  have hd : deriv ((quadraticMap c)^[1]) (priorVertex α m c) ≠ 0 := by
    rw [iterate_one,deriv_quadraticMap]
    exact mul_ne_zero two_ne_zero B.nonzero
  obtain ⟨hl,hr⟩ := outer_control G
  constructor
  · apply pullback_uniform hc (direction_norm _) B.left.landing hh hd
    rw [squareIter,pow_one,← angle_double,show 2*((f-1)/2) = f+↑(-1:ℤ) by push_cast; ring,
      direction_periodic,h.right]
    exact hr
  · apply pullback_uniform hc (direction_norm _) B.right.landing hh hd
    rw [squareIter,pow_one,← angle_double,show 2*(e/2) = e by ring,h.left]
    exact hl

/-- Only the original periodic vertex has to be avoided. The vertex
of the inverse sector maps to it after one step. -/
theorem grid_itinerary (h : GridGap α β m w e f) (hs : IsPreconnected C)
    (hi : C ⊆ mandelbrotSet) (ho : C ⊆ openWake α β w)
    (hn : ∀ c ∈ C, ∀ j, (quadraticMap c)^[j] c ≠ wakeMark α c)
    (hx : x ∈ C) (hy : y ∈ C) (i : ℕ) :
    (quadraticMap x)^[i] x ∈ zeroSector e f x (priorVertex α m x) ↔
      (quadraticMap y)^[i] y ∈ zeroSector e f y (priorVertex α m y) := by
  have hh : Continuous (fun z : ℂ => (quadraticMap z)^[i] z) := by
    convert sample_continuous 0 i using 1
    ext z : 1
    simp [returnSample]
  have hd := direction_width (show (f-1)/2 < e/2 by linarith [h.high,h.low])
    (by linarith [h.order])
  apply sector_itinerary (Y := priorVertex α m) hs hi hd hh _ hx hy
  intro c hc
  obtain ⟨_,B,_,_⟩ := grid_sheet h (hi hc) (ho hc)
  obtain ⟨ha,hb⟩ := grid_uniform h (hi hc) (ho hc)
  refine ⟨B,ha,hb,CyclicSectors.cycle_filled (hi hc) i,?_⟩
  intro he
  apply hn c hc (i+1)
  obtain ⟨_,_,G⟩ := return_at_mark h.wake (hi hc) (ho hc)
  rw [iterate_succ_apply',he]
  simpa only [priorVertex,quadraticMap_def,neg_sq] using return_tip G.gap

end LeanLibrary.Schleicher
