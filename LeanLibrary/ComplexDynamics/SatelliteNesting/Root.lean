module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Result

/-!
# Capture throughout the closed hyperbolic component
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.ExternalApproximants LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.ExteriorLogarithm
open LeanLibrary.OrbitCut LeanLibrary.CharacteristicBoundary LeanLibrary.CharacteristicGap
open LeanLibrary.SectorFrontier LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn
open LeanLibrary.ClosedPullback LeanLibrary.ProperComponent LeanLibrary.QuadraticPreimage
open LeanLibrary.WindowTransport LeanLibrary.NestedWakes LeanLibrary.MilnorGeometry
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicPointAccess LeanLibrary.RoomSeparation
open LeanLibrary.CriticalSymmetry LeanLibrary.InteriorRooms LeanLibrary.ImmediateCriticalValue
open LeanLibrary.ParabolicCriticalOrbit LeanLibrary.PetalPhases LeanLibrary.PrimitiveDynamicAccess

variable {c x y r : ℂ} {m : ℕ} {a b : ℝ} {U A : Set ℂ}

/-- The critical value is in one of the forward images of the immediate
petal room. This also works when the dynamical period drops. -/
theorem critical_room (h : UnitTime c x (m+1)) :
    ∃ (A : Set ℂ) (i : ℕ), Room c A ∧ c ∈ A ∧ MapsTo ((quadraticMap c)^[m+1]) A A ∧
      (quadraticMap c)^[i] x ∈ closure A := by
  obtain ⟨ν,hν⟩ := return_petals (unit_return_data h)
  obtain ⟨u,⟨C⟩⟩ := return_chart hν
  let P := petalPhase c C.petal
  let B := fun i => roomOf c (P i)
  have hp : ∀ i, Patch c (P i) := phase_patch (petal_patch C h.1)
  have hr : ∀ i, Room c (B i) := fun i => room_of_patch (hp i)
  have hw : LeanLibrary.ImmediateRegion.WholeRegion c (⋃ i, B i) := by
    refine ⟨iUnion_subset fun i => (room_interior (hr i)).1, ?_, ?_⟩
    · intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i+1,patch_step (hp i) (hp (i+1)) (petal_next _ _ i) hi⟩
    · rintro S hs hi ⟨z,hz,hb⟩
      obtain ⟨i,hi'⟩ := mem_iUnion.mp hb
      exact (room_maximal (hr i) hs hi ⟨z,hz,hi'⟩).trans (subset_iUnion B i)
  have he : C.petal ⊆ ⋃ i, B i := by
    apply Subset.trans _ ((seed_subset (hp 0)).2.trans (subset_iUnion B 0))
    exact fun z hz => ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (immediate_critical_value C h.1 hw he)
  refine ⟨B i,i,hr i,hi,?_,(phase_boundary C h i).1⟩
  have hh := hr i
  have hf := (interior_forward c).iterate (m+1)
  obtain ⟨w,hw⟩ := (hp i).connected.nonempty
  have H := room_maximal hh ((hh.connected.image _ (continuous_quadratic_iterate c (m+1)).continuousOn).isPreconnected)
    (image_subset_iff.mpr (hf.mono_left (room_interior hh).1))
    ⟨_,mem_image_of_mem _ ((seed_subset (hp i)).2 hw),
      (seed_subset (hp i)).2 (phase_returns (petal_returns C) i hw)⟩
  exact image_subset_iff.mp H

/-- Near a point in the closed branch, the chosen preimage of a nearby
value must be the local inverse. Properness prevents distant alternatives. -/
theorem pull_near (k : ClosedReturn c (seriesAt c) x a b m U y)
    {w : ℂ} (hw : w ∈ closure U) :
    ∀ᶠ z in 𝓝 w, (quadraticMap c)^[m+1] z ∈ characteristicSector (seriesAt c) x a b → z ∈ U := by
  let T := (quadraticMap c)^[m]
  obtain ⟨W,hW,hin⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (k.branch.analytic w hw)).mpr (k.branch.regular w hw)
  have hC : IsClosed (T '' (closure U \ interior W)) :=
    (iterate_proper c m).isClosedMap _ (isClosed_closure.sdiff isOpen_interior)
  have ht : T w ∉ T '' (closure U \ interior W) := by
    rintro ⟨z,hz,he⟩
    exact hz.2 ((k.branch.injective hw hz.1 he.symm) ▸ mem_interior_iff_mem_nhds.mpr hW)
  have hm := k.piece.branch.bijective
  rw [Nat.sub_zero] at hm
  filter_upwards [hW, (continuous_quadratic_iterate c m).continuousAt.preimage_mem_nhds
    (hC.isOpen_compl.mem_nhds ht)] with z hz htz
  intro hi
  rw [iterate_succ_apply'] at hi
  obtain ⟨v,hv,he⟩ := hm.surjOn (show T z ∈ quadraticMap c ⁻¹' characteristicSector (seriesAt c) x a b from hi)
  have hvw : v ∈ interior W := by
    by_contra hn
    exact htz ⟨v,⟨subset_closure hv,hn⟩,he⟩
  exact hin (interior_subset hvw) hz he ▸ hv

theorem root_room (k : ClosedReturn c (seriesAt c) x a b m U y) (h : UnitTime c x (m+1)) :
    ∃ B, Room c B ∧ c ∈ B ∧ MapsTo ((quadraticMap c)^[m+1]) B B ∧ x ∈ closure B ∧ B ⊆ U := by
  obtain ⟨B,i,hB,hc,hf,hi⟩ := critical_room h
  let W := characteristicSector (seriesAt c) x a b
  have hW := (base_sector k.gap).2
  have hb : B ⊆ W := by
    apply side_enters hB.connected.isPreconnected hW _ ⟨c,hc,gap_critical k.gap⟩
    refine disjoint_left.mpr fun z hz hf' => ?_
    rcases filled_sector_closure k.gap.landing (hB.inside hz) hf'.1 with rfl | hw
    · exact (unit_point_boundary h).2 ((room_interior hB).1 hz)
    · exact hf'.2 (hW.interior_eq.symm ▸ hw)
  have hx : IsPeriodicPt (quadraticMap c) (m+1) x := h.2.1
  have ho : (quadraticMap c)^[i] x ∉ W := by
    rw [← iterate_mod_minimalPeriod_eq]
    have hn := hx.minimalPeriod_pos (Nat.succ_pos m)
    have hl := (Nat.mod_lt i hn).le.trans (Nat.le_of_dvd (Nat.succ_pos m) hx.minimalPeriod_dvd)
    exact landing_avoids (orbit_pair k.gap _).left hW (fun _ ht => (orbit_avoids k.gap hl ht).1)
  have hl := closure_mono hb hi
  have hv : (quadraticMap c)^[i] x ∈ filled c :=
    (filled_iter_iff c x i).mpr ((LeanLibrary.PhaseCoincidence.trapped_cycle k).vertex.1)
  have he := (filled_sector_closure k.gap.landing hv hl).resolve_right ho
  rw [he] at hi
  have hw : x ∈ closure U := trapped_inside (LeanLibrary.PhaseCoincidence.trapped_cycle k).vertex
  obtain ⟨z,hz,hp⟩ := (mem_closure_iff_frequently.mp hi).and_eventually (pull_near k hw) |>.exists
  have hu := hp (hb (hf hz))
  have hs : B ⊆ U := by
    rw [← return_component k.result.degree hu]
    exact hB.connected.isPreconnected.subset_connectedComponentIn hz (fun _ hv => hb (hf hv))
  exact ⟨B,hB,hc,hf,hi,hs⟩

theorem root_piece (k : ClosedReturn c (seriesAt c) x a b m U y) (h : UnitTime c x (m+1)) :
    ∀ j : ℕ, ((quadraticMap c)^[m+1])^[j] c ∈ U := by
  obtain ⟨_,_,hc,hf,_,hs⟩ := root_room k h
  exact fun j => hs (hf.iterate j hc)

/-! ## The parabolic end of the component -/

open LeanLibrary.ReturnSecants LeanLibrary.RepellingPath LeanLibrary.RadialBranch LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier LeanLibrary.PetalBarrier LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier LeanLibrary.ArcBarrier LeanLibrary.BackwardHeight
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ParabolicRayMotion
open LeanLibrary.PersistentSegment LeanLibrary.RayAvoidance LeanLibrary.RationalLanding
open LeanLibrary.GapParameters LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorWitness LeanLibrary.AngularWindows LeanLibrary.FourRayReturn
open LeanLibrary.ExternalUniformization LeanLibrary.MovingReturnBoundary

variable {n q : ℕ} {P Z : ℂ → ℂ} {K : Set ℂ} {u : ℂ}

/-- The barrier for a radial approach can be taken in any prescribed disk. -/
theorem small_barrier (h : RepellingApproach n q c x P Z)
    {B : ℂ} {ρ ε : ℝ} (ha : B ≠ 0) (hr : 0 < ρ)
    (hd : DriftBox q B (movingMap n P Z) ρ) (he : 0 < ε) :
    ∃ k : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ScoreBarrier (movingMap n P Z t) (petalScore q B k t) ∧
        ∀ v, 0 ≤ petalScore q B k t v → ‖v‖ < ε := by
  obtain ⟨s,hs,hn⟩ := moving_nonzero h.toMovingReturn
  obtain ⟨k,δ,hk,hδ,hb⟩ := score_local h.order ha (lt_min (lt_min hr hs) he)
  refine ⟨k,?_⟩
  filter_upwards [time_window q (lt_min hr hs) hδ] with t ht
  obtain ⟨ht,ht',htδ,hm⟩ := ht
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht'
  refine ⟨⟨slice_score _ _ _ _,?_,?_⟩,fun v hv => (lt_min_iff.mp (hb t htδ v hv)).2⟩
  · intro v hv
    have hv' : v ≠ 0 := by
      rintro rfl
      exact (score_center h.order B k ht).ne' hv
    obtain ⟨h1,h2⟩ := lt_min_iff.mp (lt_min_iff.mp (hb t htδ v hv.ge)).1
    exact image_of_wall h.order ha hk ht hm hv' (hn t ht.le ht2 v h2 hv') hv (hd t ht.le ht1 v h1 hv')
  · intro v hv hi
    by_contra hn'
    have hD := hd t ht.le ht1 v (lt_min_iff.mp (lt_min_iff.mp (hb t htδ v hi)).1).1 hn'
    rw [hv] at hD
    exact (only_center h.order ha hk ht hm hn' hD).not_ge hi

theorem path_avoidance (h : RepellingApproach n q c x P Z) (hc : c ∈ mandelbrotSet)
    (hu : periodicDirection n u) (hl : landsAt c u x)
    (hk : IsCompact K) (hn : Disjoint K (endTrace c u x)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Disjoint K (endTrace (P t) u (Z t)) := by
  obtain ⟨ε,hε,hi⟩ := end_clearance hk hn
  obtain ⟨A,ha,r,hr,hd⟩ := drift_box h
  obtain ⟨k,hk'⟩ := small_barrier h ha hr hd (half_pos hε)
  obtain ⟨h0,h1,h2⟩ := base_arc_data h hc hu hl
  have he := dyadic_greater h.positive
  obtain ⟨s,hs,hw⟩ := positive_segment h.order ha hr hd he h1 h0 (base_never_zero h hc hu.1 hl) h2 k
  obtain ⟨B,hB⟩ := compact_roof hk
  obtain ⟨hp,hz⟩ := map_to_set h
  filter_upwards [hk',persistent_segment h hc hu.1 hs hw,real_path_values h,
    ((continuous_snd.tendsto ((0:ℝ),x)).comp hz).eventually (ball_mem_nhds x (half_pos hε)),hp.eventually (arc_disjoint hc hu.1 hk hn hs B)]
    with t ht hseg hm hz' harc
  have hx : dist (Z t) x < ε / 2 := hz'
  have hM := interior_subset hm.1
  refine ray_disjoint (hi (mem_ball.mpr (hx.trans (half_lt_self hε)))) ?_ harc (hB _ hM)
    (fun _ hv => height_on_ray hM hu.1 hv)
  intro v hv hv'
  obtain ⟨hw',hf⟩ := relative_arc (P := P) (Z := Z) (t := t) hM hu
  obtain ⟨j,hj⟩ := time_reaches he hv s
  have hl' := ht.2 _ (arc_positive hw' ht.1 hf he hs hseg hv
    (hv'.trans (le_mul_of_one_le_left hs.le he.le)) hj).le
  apply hi
  rw [mem_ball]
  refine lt_of_le_of_lt (dist_triangle _ (Z t) _) ?_
  rw [dist_eq_norm]
  exact (add_lt_add hl' hx).trans_eq (add_halves ε)

theorem wall_pair (hg : CharacteristicGap c (seriesAt c) x a b m) :
    frontier (characteristicSector (seriesAt c) x a b) =
      endTrace c (direction a) x ∪ endTrace c (direction b) x := by
  rw [characteristicSector,sector_frontier hg.landing hg.lower hg.upper,trace_pair hg.landing]
  ext; simp [endTrace, or_assoc]

theorem path_boundary (h : RepellingApproach (m+1) q c x P Z)
    (hg : CharacteristicGap c (seriesAt c) x a b m)
    (hk : IsCompact K) (hi : K ⊆ characteristicSector (seriesAt c) x a b) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ v, CharacteristicGap (P t) (seriesAt (P t)) v a b m →
      Disjoint K (frontier (characteristicSector (seriesAt (P t)) v a b)) := by
  have hd := (disjoint_frontier_iff_isOpen.mpr (base_sector hg).2).symm.mono_left hi
  rw [wall_pair hg,disjoint_union_right] at hd
  have hc := hg.landing.parameter
  have hl := period_of_return hg.leftReturn
  filter_upwards [path_avoidance h hc hl hg.landing.left.landing hk hd.1,
    path_avoidance h hc (period_of_return hg.rightReturn) hg.landing.right.landing hk hd.2,
    radial_landing h hc hl hg.landing.left.landing] with t ha hb ht
  intro v hv
  have he : v = Z t := landing_unique hv.landing.left.landing ht
  rw [wall_pair hv,he,disjoint_union_right]
  exact ⟨ha,hb⟩

theorem compact_image_control (hk : IsCompact K) (ho : IsOpen A)
    (hi : MapsTo ((quadraticMap c)^[n]) K A) :
    ∃ L, IsCompact L ∧ L ⊆ A ∧ ∀ᶠ d in 𝓝 c, MapsTo ((quadraticMap d)^[n]) K L := by
  obtain ⟨L,hL,h1,h2⟩ := exists_compact_between (hk.image (continuous_quadratic_iterate c n)) ho hi.image_subset
  let F := fun w : ℂ × ℂ => (quadraticMap w.1)^[n] w.2
  have hW : F ⁻¹' interior L ∈ (𝓝 c) ×ˢ (𝓝ˢ K) := hk.mem_prod_nhdsSet_of_forall (fun t ht => by
    rw [← nhds_prod_eq]
    exact (joint_continuity n).1.continuousAt.tendsto
      (isOpen_interior.mem_nhds (h1 (mem_image_of_mem _ ht))))
  obtain ⟨T,ht,W,hw,hh⟩ := Filter.mem_prod_iff.mp hW
  exact ⟨L,hL,h2,mem_of_superset ht (fun d hd _ hz =>
    interior_subset (show F (d,_) ∈ interior L from hh ⟨hd,subset_of_mem_nhdsSet hw hz⟩))⟩

open LeanLibrary.CriticalVisits LeanLibrary.CriticalReturnTests LeanLibrary.MarkedWake
open LeanLibrary.WakePeriods LeanLibrary.TowerCriticalVisits LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterLanding LeanLibrary.ExactApproach LeanLibrary.ClosedWake
open LeanLibrary.HyperbolicLanding LeanLibrary.PeriodicLanding LeanLibrary.ConstantPortrait
open LeanLibrary.ReturnLocus LeanLibrary.FiniteReturnFrontier LeanLibrary.SatelliteWakeMark

/-- Only the two *outer* rays have to be controlled. A compact path to
the exterior window stays in the same component of their pullback. -/
theorem enter_sample (h : RepellingApproach (m+1) q r x P Z)
    (k : ClosedReturn r (seriesAt r) x a b m U y)
    (hw : WakeData a b m r) {j : ℕ} (hj : returnSample m j r ∈ U) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ sampleRegion a b m j r := by
  let w := (b-a)/(2:ℝ)^(m+1)
  have hg := k.gap
  have hc := hg.landing.parameter
  have ho := k.result.degree.source
  have hp := hg.landing.left.chart
  have hpos : 0 < w := div_pos (sub_pos.mpr hg.lower) (by positivity)
  obtain ⟨z,hz⟩ := (window_connected hp (show a < a+w by linarith)).nonempty
  have hzw : z ∈ U ∩ outside r := by rw [k.result.windows]; exact Or.inl hz
  obtain ⟨L,hL,hcL,hLi,hjL,hzL⟩ := compact_path ho k.result.degree.connected hj hzw.1
  obtain ⟨B,hB,hcB,hBi,hjB,hzB⟩ := path_buffer ho hL hcL hLi hjL hzL
  obtain ⟨M,hM,hMi,hMt⟩ := compact_image_control hB (base_sector hg).2
    (k.result.degree.maps.mono_left hBi)
  obtain ⟨v,hv,he⟩ := select_coordinate hc hzw.2
  have hzv := external_neighborhood hc hv (he.symm ▸ hzB : B ∈ 𝓝 (externalPoint (seriesAt r) v))
  have hvw : externalPoint (seriesAt r) v ∈ twoWindows (seriesAt r) a b w := by
    rw [he]; exact Or.inl hz
  have ht := (map_to_set h).1
  filter_upwards [path_boundary h hg hM hMi, ht.eventually hzv, ht.mono_right nhdsWithin_le_nhds |>.eventually hMt,
    ht.eventually (self_mem_nhdsWithin),path_identification hg hw h,
    ((sample_continuous m j).continuousWithinAt.tendsto.comp ht).eventually hjB]
    with t hd hz' hm hh ha hj'
  obtain ⟨_,V,g⟩ := return_at_mark hw hh ha.1
  have hout : externalPoint (seriesAt (P t)) v ∈ V := by
    apply (in_by_windows g hv).mpr
    refine (transport_both hp g.gap.landing.left.chart ?_).mp hvw
    intro i j g' f e he' hi
    exact transport_one he' hv hi
  have hb : Disjoint B (frontier V) := by
    refine disjoint_left.mpr fun z' hz' hf => ?_
    exact disjoint_left.mp (hd _ g.gap) (hm hz')
      (frontier_maps g.piece.degree (continuous_quadratic_iterate _ _) hf)
  exact (inside_sample hw hh ha.1).mpr
    ((test_by_piece g).mpr (subset_closure ((same_membership hcB g.piece.degree.source hb hj' hz').mpr hout)))

theorem root_time (hw : WakeData a b m r) (hg : CharacteristicGap r (seriesAt r) x a b m) :
    UnitTime r x (m+1) := by
  obtain ⟨z,hz,ht⟩ := (landing_parabolic (Nat.succ_pos m) (period_of_return hg.leftReturn) hw.left).2.1
  exact (landing_unique hz hg.landing.left.landing) ▸ ht

variable {J : Set ℂ}

theorem sample_in_component (hr : IsRoot (m+1) J r) (hw : WakeData a b m r)
    (hg : CharacteristicGap r (seriesAt r) x a b m) (j : ℕ) :
    (J ∩ sampleRegion a b m j r).Nonempty := by
  have ht := root_time hw hg
  obtain ⟨q,P,Z,hp⟩ := repelling_approach hr.2.2 ht
  obtain ⟨U,y,k⟩ := closed_return_exists hg
  obtain ⟨S,hs,hS,hc⟩ := small_path_image hp.param hp.base hp.enters
    (enter_sample hp k hw (root_piece k ht j) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ sampleRegion a b m j r)
  obtain ⟨d,hd⟩ := hs.nonempty
  exact ⟨d,piece_in_child hr hs (fun _ hz => (hS hz).1) hc hd,(hS hd).2⟩

/-- Each finite sample is locally constant as a test on the hyperbolic
component. The witness near the root is allowed to depend on the sample. -/
theorem component_capture (hr : IsRoot (m+1) J r) (hw : WakeData a b m r)
    (hg : CharacteristicGap r (seriesAt r) x a b m) :
    closure J ⊆ returnLocus a b m r := by
  have hi := (child_in_wake hr (root_time hw hg) hg hw).1
  obtain ⟨hs,hm,_,_⟩ := child_properties hr
  have hl : J ⊆ locus (m+1) := by
    obtain ⟨d,_,he⟩ := hr.1
    rw [he]
    exact connectedComponentIn_subset _ _
  apply closure_minimal _ (return_locus_compact hw).1.isClosed
  intro d hd
  refine mem_iInter.mpr fun j => ?_
  let T := sampleRegion a b m j r
  have ht : ∀ e ∈ J, ∀ᶠ z in 𝓝[J] e, e ∈ T ↔ z ∈ T := by
    intro e he
    obtain ⟨y,U,k⟩ := return_at_mark hw (hm he) (hi he)
    have hn : returnSample m j e ∉ frontier U := by
      intro hf
      obtain ⟨w,ha⟩ := hl he
      obtain ⟨hc,_,hF,hb⟩ := basin_data ha
      have hy := hb ((hF.iterate (m+1)).iterate (j+1) hc)
      have heq : returnSample m (j+1) e = _ := (sample_on_frontier k hf).1
      change returnSample m (j+1) e ∈ Dynamics.fatouSet _ at hy
      rw [heq] at hy
      exact (landing_julia k.gap.landing.left.chart.toExternalSeries k.gap.landing.left.unit
        k.gap.landing.left.landing) hy
    filter_upwards [self_mem_nhdsWithin,
      (sample_stable hw (hi he) k hn).filter_mono (nhdsWithin_mono e hm)] with z hz hp
    exact ((inside_sample hw (hm he) (hi he)).trans hp.2.symm).trans (inside_sample hw (hm hz) (hi hz)).symm
  obtain ⟨e,he,ht'⟩ := sample_in_component hr hw hg j
  exact (constant_on_subtype (P := fun z => z ∈ T) hs (clopen_on_subtype (local_on_subtype ht)) he hd).mp ht'

end LeanLibrary.SatelliteNesting
