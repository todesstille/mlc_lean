module

public import LeanLibrary.ComplexDynamics.Schleicher.CopyLimit

/-! Locating parameter impressions relative to a periodic ray pair. -/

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

private theorem arc_closed (α β : ℝ) : IsClosed (direction '' Icc α β) :=
  (isCompact_Icc.image (show Continuous direction by unfold direction; fun_prop)).isClosed

private theorem complementary_arc (ha : ‖u‖ = 1) :
    u ∉ gapArc α β ↔ u ∈ direction '' Icc β (α+1) := by
  constructor
  · intro hn
    obtain ⟨s,_,rfl⟩ := normalized_direction ha
    obtain ⟨t,⟨ht,ht'⟩,he⟩ := lift_angle s α
    rcases ht.eq_or_lt with he'|h
    · subst t
      exact ⟨α+1,⟨by
          by_contra! h
          apply hn
          exact ⟨α+1,⟨by linarith,h⟩,by simpa using
            (ExteriorSector.direction_periodic α 1).trans he⟩,le_rfl⟩,
        by simpa using (ExteriorSector.direction_periodic α 1).trans he⟩
    exact ⟨t,⟨le_of_not_gt (fun hl => hn ⟨t,⟨h,hl⟩,he⟩),ht'.le⟩,he⟩
  rintro ⟨t,ht,rfl⟩
  exact complement_gap ht.1 ht.2

private theorem phase_limit (hu : ‖u‖ = 1) :
    Tendsto (fun z => paramPhase (mandelPoint z)) (𝓝[puncturedBall] u) (𝓝 u) := by
  have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) u :=
    continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (by simp [hu])
  have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝[puncturedBall] u) (𝓝 u) := by
    simpa [hu] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := puncturedBall))
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [paramPhase,mandel_right hz]

theorem impression_side (hw : WakeData α β m w) (hu : ‖u‖ = 1)
    (hi : x ∈ impression u) (hn : x ≠ w)
    (ha : u ≠ direction α) (hb : u ≠ direction β) :
    x ∈ openWake α β w ↔ u ∈ gapArc α β := by
  obtain ⟨_,_,_,hg,hc⟩ := hw.witness
  have he (z : ℂ) (hz : z ∈ puncturedBall) : mandelPoint z ∈ openWake α β w ↔
      paramPhase (mandelPoint z) ∈ gapArc α β := by
    rw [wake_identification hg hc hw.left hw.right]
    exact exterior_window_iff hg hc (mandel_maps hz)
  constructor
  · intro hx
    by_contra h
    suffices ht : u ∈ closure (gapArc α β) from
      (arc_boundary ht (arc_closed _ _) h).elim ha hb
    apply mem_closure_iff_nhds.mpr
    intro V hV
    have hh := frequently_map.mp
      (clusterPt_iff_frequently.mp hi _ ((wake_open hw).mem_nhds hx))
    obtain ⟨z,hz,hz',hh'⟩ := (hh.and_eventually (eventually_mem_nhdsWithin.and
      (show ∀ᶠ z in 𝓝[puncturedBall] u, paramPhase (mandelPoint z) ∈ V from phase_limit hu hV))).exists
    exact ⟨_,hh',(he z hz').mp hz⟩
  intro hi'
  have ht : x ∈ closure (openWake α β w) := by
    have hh : u ∉ direction '' Icc β (α+1) := mt (complementary_arc hu).mpr (not_not.mpr hi')
    apply ClusterPt.mem_closure_of_mem hi
    apply mem_map.mpr
    filter_upwards [eventually_mem_nhdsWithin,
      phase_limit hu ((arc_closed β (α+1)).isOpen_compl.mem_nhds hh)] with z hz hz'
    refine (he z hz).mpr (by_contra (fun hn => hz' ?_))
    exact (complementary_arc (by
      change ‖paramPhase (mandelPoint z)‖ = 1
      unfold paramPhase
      rw [mandel_right hz,norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz.2)])).mp hn
  by_contra h
  exact hn ((root_in_plane hw).subset ⟨impression_member hu hi,ht,fun h' => h (interior_subset h')⟩)

private theorem segment_constant (hc : IsPreconnected B)
    (hu : ∀ z ∈ B, ‖z‖ = 1)
    (ha : direction α ∉ B) (hb : direction β ∉ B)
    (hx : x ∈ B) (hy : y ∈ B) (hi : x ∈ gapArc α β) : y ∈ gapArc α β := by
  let L := (direction '' Icc α β)ᶜ
  let R := (direction '' Icc β (α+1))ᶜ
  have he (z : ℂ) (hz : z ∈ B) (ht : z ∈ direction '' Icc α β) :
      z ∈ gapArc α β := by
    obtain ⟨l,hl,rfl⟩ := ht
    exact ⟨l,⟨hl.1.lt_of_ne (by rintro rfl; exact ha hz),
      hl.2.lt_of_ne (by rintro rfl; exact hb hz)⟩,rfl⟩
  have hr (z : ℂ) (hz : z ∈ B) : z ∈ R ↔ z ∈ gapArc α β :=
    (not_congr (complementary_arc (hu z hz)).symm).trans not_not
  by_contra hn
  have hsub : B ⊆ R ∪ L := fun z hz => or_iff_not_imp_right.mpr
    (fun h => (hr z hz).mpr (he z hz (not_not.mp h)))
  obtain ⟨z,hz,h₁,h₂⟩ := hc R L (arc_closed _ _).isOpen_compl (arc_closed _ _).isOpen_compl
    hsub ⟨x,hx,(hr x hx).mpr hi⟩ ⟨y,hy,mt (he y hy) hn⟩
  exact h₂ (image_mono Ioo_subset_Icc_self ((hr z hz).mp h₁))

/-- If two impressions meet the same copy, any periodic cut separating
the two contact points must have an angle on every connecting arc. -/
theorem impression_arc (hw : WakeData α β m w) (hx : x ∈ returnLocus α β m w)
    (hy : y ∈ returnLocus α β m w) (hi : x ∈ impression u) (hj : y ∈ impression v)
    (hc : IsPreconnected B) (hu : u ∈ B) (hv : v ∈ B) (hn : ∀ z ∈ B, ‖z‖ = 1)
    (he : ∀ z ∈ B, z ∈ angularCantor α β m → ∀ j : ℕ, 0 < j → squareIter j z ≠ z) :
    y ∈ periodicFiber x := by
  have hm := (return_locus_compact hw).2.1
  have h₁ := (hm hx).1
  have h₂ := (hm hy).1
  refine ⟨h₂,fun h => ?_⟩
  obtain ⟨Q,g,hq,hr,ht⟩ := (periodic_iff h₁ h₂).mp h
  have hg := (frame g).wake
  have hq' : Q.point ∈ returnLocus α β m w := by
    by_contra hq'
    have hh := (return_connected hw).isPreconnected.subset_connectedComponentIn hx
      (fun z hz => off_wall hg (hm hz).1 (fun h => hq' (h ▸ hz))) hy
    exact ht ((component_test hg h₁ h₂ hq hr).mp hh)
  have he' (z : ℂ) (hz : z ∈ PeriodicParameterPair.parameterAccess Q.point) : z ∉ B := by
    obtain ⟨j,hj,hp⟩ := hz.2
    exact fun hb => he z hb (parabolic_cantor hw hq' hz) j hj hp.2
  have ha : direction (frame g).a ∉ B := he' _ (ray_mem g false)
  have hb : direction (frame g).b ∉ B := he' _ (ray_mem g true)
  apply ht
  unfold side
  rw [impression_side hg (hn _ hu) hi hq (by rintro he; exact ha (he ▸ hu))
    (by rintro he; exact hb (he ▸ hu)),impression_side hg (hn _ hv) hj hr
    (by rintro he; exact ha (he ▸ hv)) (by rintro he; exact hb (he ▸ hv))]
  exact ⟨segment_constant hc hn ha hb hu hv,segment_constant hc hn ha hb hv hu⟩

end LeanLibrary.Schleicher
