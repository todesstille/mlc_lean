module

public import LeanLibrary.ComplexDynamics.Schleicher.Incident

/-! The boundary of a deep fiber is covered by one or two full impressions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Metric Filter Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.TwoWakeSides
open LeanLibrary.FiniteRayCuts LeanLibrary.ParameterRayCuts LeanLibrary.PairComplement
open LeanLibrary.WindowFrontier LeanLibrary.SatelliteNesting LeanLibrary.SectorCoordinates
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.CriticalCoordinate
variable {x y z u v r w : ℂ} {B U M : Set ℂ} {P Q : Root}
  {α β s t : ℝ} {m n i j : ℕ}

open LeanLibrary.InnerDirections LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair
open LeanLibrary.RayExceptions LeanLibrary.RationalLanding LeanLibrary.RayPersistence
open LeanLibrary.Tuning.CriticalRay LeanLibrary.MilnorGeometry

open LeanLibrary.OutsideGap LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {S : ∀ i, LevelSector p B' θ roots i} {ε : ℝ}

open LeanLibrary.MandelbrotConnected LeanLibrary.FiniteCutCore LeanLibrary.CompactSides
open LeanLibrary.ClosedWake LeanLibrary.FiniteFrontierTests

theorem deep_compact (hx : DeepReturns x) : IsCompact (fiber x) := by
  rw [(deep_fibers hx).1]
  exact periodic_compact (deep_member hx)

/-- An interior component of M cannot be split by any of the copies.
This also covers a hypothetical nonhyperbolic interior component. -/
theorem deep_boundary (hx : DeepReturns x) :
    frontier (fiber x) = fiber x ∩ frontier mandelbrotSet := by
  have hm : fiber x ⊆ mandelbrotSet := fun _ h => h.1
  refine Subset.antisymm ?_ (fun _ hz =>
    ⟨subset_closure hz.1,fun h => hz.2.2 (interior_mono hm h)⟩)
  intro z hz
  have hi := (deep_compact hx).isClosed.frontier_subset hz
  refine ⟨hi,subset_closure hi.1,fun ho => hz.2 ?_⟩
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
  apply mem_interior_iff_mem_nhds.mpr
  rw [(deep_fibers hx).2]
  apply mem_of_superset (ball_mem_nhds z hε)
  refine subset_iInter fun P => subset_iInter fun hp => ?_
  have hsub : ball z ε ⊆ interior P.locus ∪ P.locusᶜ := by
    intro w hw
    refine or_iff_not_imp_right.mpr fun h => ?_
    by_contra hn
    have hh : w ∈ frontier P.locus := ⟨subset_closure (not_not.mp h),hn⟩
    exact (P.locus_frontier.subset hh).2.2 (hb hw)
  have hz' : z ∈ ball z ε := mem_ball_self hε
  have hi' := periodic_inside hx hp ((deep_fibers hx).1.subset hi)
  have hh : z ∈ interior P.locus := (hsub hz').resolve_right (fun h => h hi')
  exact (isPreconnected_ball.subset_left_of_subset_union isOpen_interior
    P.locus_compact.isClosed.isOpen_compl (disjoint_left.mpr fun _ h h' => h' (interior_subset h))
      hsub ⟨z,hz',hh⟩).trans interior_subset

theorem deep_boundary_connected (hx : DeepReturns x) : IsConnected (frontier (fiber x)) := by
  have hk := deep_compact hx
  have hn : (frontier (fiber x)).Nonempty := by
    apply nonempty_frontier_iff.mpr
    exact ⟨⟨x,mem_fiber (deep_member hx)⟩,fun h =>
      (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ))
        (isCompact_univ_iff.mp (h ▸ hk))⟩
  refine ⟨hn,connected_core_test (hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset) ?_⟩
  intro U ho hu
  rw [deep_boundary hx] at hu ⊢
  obtain ⟨N,hN⟩ := high_in_neighborhood hx (ho.union isClosed_frontier.isOpen_compl)
    (fun z hz => or_iff_not_imp_right.mpr fun h => hu ⟨hz,not_not.mp h⟩)
  obtain ⟨P,hp,hi,_⟩ := deep_root hx N
  refine ⟨frontier P.locus,?_,?_,?_⟩
  · let _ := isConnected_iff_connectedSpace.mp mandelbrot_frontier_connected
    rw [← P.range_atBoundary]
    exact isConnected_range (continuous_subtype_val.comp P.continuous_onFrontier)
  · rw [P.locus_frontier]
    exact inter_subset_inter_left _ ((deep_fibers hx).1.subset.trans (periodic_inside hx hi))
  · rw [P.locus_frontier]
    exact fun _ h => (hN P hp.le hi h.1).resolve_right (fun he => he h.2)

theorem boundary_impressions (hx : DeepReturns x) :
    frontier (fiber x) = ⋃ u ∈ incident x, impression u := by
  rw [deep_boundary hx]
  refine Subset.antisymm ?_ (iUnion₂_subset fun u hu => fun z hz =>
    ⟨incident_subset hx hu hz,impression_frontier hu.1 hz⟩)
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,b,m,r,hw,_,hi⟩ := hx 0
  let P : Root := ⟨r,m+1,(root_portrait hw).1⟩
  have hp : x ∈ P.locus := by rwa [P.locus_eq hw]
  have hzP : z ∈ frontier P.locus := P.locus_frontier.symm.subset
    ⟨periodic_inside hx hp ((deep_fibers hx).1.subset hz),hz'⟩
  have hh : frontier P.locus ⊆ Prod.snd '' closure (periodicTrace a b m r) := by
    rw [← P.closure_products]
    apply closure_minimal _ ((trace_compact hw).image continuous_snd).isClosed
    rintro _ ⟨Q,rfl⟩
    obtain ⟨u,hu,hl⟩ := formal_parameter_ray (P.tune Q).parabolic
    have hi' : (P.tune Q).point ∈ P.locus := by
      rw [← P.range_onM]
      exact ⟨_,P.onM_root _ (parabolic_in_set Q.parabolic)⟩
    rw [P.locus_eq hw] at hi'
    exact ⟨(u,_),subset_closure ⟨hi',hl,_,(P.tune Q).positive,hu.1⟩,rfl⟩
  obtain ⟨⟨u,z'⟩,h,rfl⟩ := hh hzP
  have hm : z' ∈ impression u := trace_impression h
  exact mem_iUnion₂.mpr ⟨u,⟨cantor_unit (trace_bound hw h).1,z',hm,hz⟩,hm⟩

/-- The two directions are allowed to coincide. Each full impression
is contained in the fiber. They cover its boundary and must intersect. -/
theorem boundary_pair (hx : DeepReturns x) :
    ∃ u v, incident x = {u,v} ∧ frontier (fiber x) = impression u ∪ impression v ∧
      (impression u ∩ impression v).Nonempty := by
  have hc := deep_boundary_connected hx
  obtain ⟨z,hz⟩ := hc.nonempty
  rw [boundary_impressions hx] at hz
  obtain ⟨u,hu,_⟩ := mem_iUnion₂.mp hz
  obtain ⟨v,hv,he⟩ : ∃ v ∈ incident x, incident x = {u,v} := by
    by_cases h : ∃ v ∈ incident x, u ≠ v
    · obtain ⟨v,hv,hn⟩ := h
      exact ⟨v,hv,incident_pair hx hu hv hn⟩
    refine ⟨u,hu,?_⟩
    ext y
    simp only [mem_insert_iff,mem_singleton_iff,or_self]
    exact ⟨fun hy => by_contra (fun he => h ⟨y,hy,Ne.symm he⟩),by rintro rfl; exact hu⟩
  have hb : frontier (fiber x) = impression u ∪ impression v := by
    rw [boundary_impressions hx,he]
    simp
  refine ⟨u,v,he,hb,?_⟩
  rw [hb] at hc
  by_contra h
  have he' : (impression u ∪ impression v) ∩ (impression u ∩ impression v) = ∅ :=
    eq_empty_of_forall_notMem fun y hy => h ⟨y,hy.2⟩
  have hi (w : ℂ) : IsClosed (impression w) := isClosed_setOfPred_clusterPt
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected _ _
    (hi u) (hi v) (Subset.refl _) he' with h₁|h₂
  · obtain ⟨y,hy⟩ := impression_nonempty hv.1
    exact h ⟨y,h₁ (Or.inr hy),hy⟩
  · obtain ⟨y,hy⟩ := impression_nonempty hu.1
    exact h ⟨y,hy,h₂ (Or.inl hy)⟩

theorem impression_diameter (hx : DeepReturns x) :
    ∃ u v, incident x = {u,v} ∧
      max (diam (impression u)) (diam (impression v)) ≤ diam (fiber x) ∧
      diam (fiber x) ≤ diam (impression u) + diam (impression v) := by
  obtain ⟨u,v,h,hb,hi⟩ := boundary_pair hx
  have hk := deep_compact hx
  refine ⟨u,v,h,max_le ?_ ?_,?_⟩
  · exact diam_mono (incident_subset hx (by rw [h]; exact Or.inl rfl)) hk.isBounded
  · exact diam_mono (incident_subset hx (by rw [h]; exact Or.inr rfl)) hk.isBounded
  rw [Root.diam_frontier hk,hb]
  exact diam_union' hi

/-- All approaches from the exterior are included. A radial landing
alone would not suffice in the reverse implication. -/
theorem deep_trivial_iff_impressions (hx : DeepReturns x) :
    fiber x = {x} ↔ ∀ u ∈ incident x, (impression u).Subsingleton := by
  constructor
  · intro h u hu
    have hs := (incident_subset hx hu).trans h.subset
    exact fun _ ha _ hb => (mem_singleton_iff.mp (hs ha)).trans
      (mem_singleton_iff.mp (hs hb)).symm
  intro h
  obtain ⟨u,v,he,_,hd⟩ := impression_diameter hx
  rw [diam_subsingleton (h u (by rw [he]; exact Or.inl rfl)),
    diam_subsingleton (h v (by rw [he]; exact Or.inr rfl)),add_zero] at hd
  have hm := mem_fiber (deep_member hx)
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr hm)
  exact mem_singleton_iff.mpr (dist_le_zero.mp
    ((dist_le_diam_of_mem (deep_compact hx).isBounded hy hm).trans hd))

theorem satellite_impression_test (h : SatelliteChain p B' θ roots)
    (hi : ∀ i, x ∈ levelLocus S i) :
    Tendsto (fun i => diam (levelLocus S i)) atTop (𝓝 0) ↔
      ∀ u ∈ ⋂ i, levelAngles S i, (impression u).Subsingleton := by
  rw [← satellite_trivial_iff h hi,deep_trivial_iff_impressions (deep_of_levels h S hi),
    tower_incident h hi]

end LeanLibrary.Schleicher
