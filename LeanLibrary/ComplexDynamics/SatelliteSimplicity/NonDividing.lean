module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Access

/-!
# Unique access and connectedness after deleting the vertex
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSimplicity

open Complex Function Filter Set Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.RadialAccess LeanLibrary.ExteriorApproaches LeanLibrary.NonDividingAccess
open LeanLibrary.SemicircleLift

variable {F H : ℂ → ℂ} {r : ℝ} {u z : ℂ}
variable {D K : Set ℂ} {f : ℂ → ℂ}
variable {w v x : ℂ} {n : ℕ}

/-! ## From an invariant approach to a non-dividing vertex -/

theorem direction_fixed {C : Set ℂ} (hc : IsConnected C) (hk : IsCompact C)
    (hu : ∀ z ∈ C, ‖z‖ = 1) (hs : ∀ z ∈ C, -z ∉ C)
    (hh : ContinuousOn H C) (hm : MapsTo H C C) : ∃ w ∈ C, H w = w := by
  obtain ⟨u,hh'⟩ := hc.nonempty
  have hn := nz (hu _ hh')
  let A := fun z : ℂ => Complex.arg (z/u)
  have he : ∀ z ∈ C, arc u (A z) = z := by
    intro z hz
    have ht := Complex.norm_mul_exp_arg_mul_I (z/u)
    rw [norm_div,hu _ hz,hu _ hh',div_one,ofReal_one,one_mul] at ht
    rw [arc,ht,mul_div_cancel₀ _ hn]
  have ha : ContinuousOn A C := by
    intro z hz
    have ha' : z/u ∈ slitPlane := by
      refine mem_slitPlane_iff_arg.mpr ⟨fun h => ?_,div_ne_zero (nz (hu _ hz)) hn⟩
      have hi := he z hz
      change A z = Real.pi at h
      rw [arc,h,Complex.exp_pi_mul_I,mul_neg_one] at hi
      exact hs _ hh' (hi.symm ▸ hz)
    exact ((Complex.continuousAt_arg ha').comp (f := fun z : ℂ => z/u) (continuousAt_id.div_const u)).continuousWithinAt
  obtain ⟨s,hS,hmin⟩ := hk.exists_isMinOn hc.nonempty ha
  obtain ⟨t,hT,hmax⟩ := hk.exists_isMaxOn hc.nonempty ha
  obtain ⟨w,hw,hw'⟩ := hc.isPreconnected.intermediate_value₂ hS hT ha (ha.comp hh hm)
    (hmin (hm hS)) (hmax (hm hT))
  exact (show ∃ w ∈ C, H w = w from ⟨w,hw,(he _ (hm hw)).symm.trans
    ((congrArg (arc u) hw'.symm).trans (he _ hw))⟩)

theorem collar_apply (p : OuterMap K f) (b : Collar K f F H r) (hz : z ∉ K)
    (hu : r < ‖outerCoord f z‖) : H (outerCoord f z) = outerCoord f (F z) := by
  have hi := point_inside p hz
  have hh : outerCoord f z ∈ outerBand r := ⟨hu, by simpa [unitBall,mem_ball] using hi.1.1⟩
  rw [b.eq hh,collarMap,hi.2]

/-- The cluster set of directions is a compact connected subset of the
circle without antipodal pairs. Its forward invariance gives a fixed access. -/
theorem fixed_approach (p : OuterMap K f) (b : Collar K f F H r)
    (hs : SymmetricSet K) (hx : x ≠ 0)
    {A : ℕ → Set ℂ} (ha : ShrinkingApproach K A x)
    (ht : ∀ i, ∃ j, MapsTo F (A j) (A i)) :
    ∃ w ∈ accesses K f x, H w = w := by
  have hc := approach_continuum p ha
  have hk : IsCompact (approachSet f A) := (approach_compact p ha 0).1.of_isClosed_subset
    (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0)
  have hu : ∀ u ∈ approachSet f A, ‖u‖ = 1 := fun _ h => (approach_lands p ha h).1
  have hd : ∀ u ∈ approachSet f A, -u ∉ approachSet f A := by
    intro u h h'
    exact access_distinct (approach_lands p ha h')
      (opposite_access p hs (approach_lands p ha h)) (opposite_tip hx) rfl
  have hh : ContinuousOn H (approachSet f A) := fun _ hz =>
    (b.hol _ (hu _ hz)).continuousAt.continuousWithinAt
  suffices MapsTo H (approachSet f A) (approachSet f A) by
    obtain ⟨w,hw,he⟩ := direction_fixed hc hk hu hd hh this
    exact ⟨w,approach_lands p ha hw,he⟩
  intro u hm
  obtain ⟨U,ho,hi,he⟩ := outer_avoid_disk p b.lt
  obtain ⟨n,hn⟩ := ha.small U (ho.mem_nhds (hi ha.target))
  apply mem_iInter.mpr
  intro i
  obtain ⟨j,hj⟩ := ht i
  have hc' := (b.hol _ (hu _ hm)).continuousAt.continuousWithinAt.mem_closure_image
    (mem_iInter.mp hm (max n j))
  refine closure_mono ?_ hc'
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have hy := ha.outside _ hz
  rw [collar_apply p b hy (he _ (hn (ha.nested (le_max_left n j) hz)) hy)]
  exact mem_image_of_mem _ (hj (ha.nested (le_max_right n j) hz))

theorem access_maps (h : Restriction F D K) (p : OuterMap K f)
    (b : Collar K f F H r) (hx : x ∈ K) (he : F x = x) :
    MapsTo H (accesses K f x) (accesses K f x) := by
  intro u hu
  refine ⟨b.circle _ hu.1,radial_of_approach p (b.circle _ hu.1) ?_⟩
  intro ε hε
  have ht : Tendsto (fun t => outerPoint K f (radialIn u t)) (𝓝[>] (0:ℝ)) (𝓝 x) := hu.2
  have hh : Tendsto (fun t => F (outerPoint K f (radialIn u t))) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa only [he,comp_def] using (h.entire.continuous.tendsto x).comp ht
  have hm := (b.hol _ hu.1).eventually_analyticAt
  have hg : Continuous (radialIn u) := by unfold radialIn; fun_prop
  have hl : Tendsto (radialIn u) (𝓝[>] (0:ℝ)) (𝓝 u) := by
    simpa [radialIn] using ((hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hp := (radial_band hu.1 b.lt).and ((ht.eventually (h.opened.eventually_mem
    (h.inside hx))).and ((hh.eventually (ball_mem_nhds x hε)).and (hl.eventually hm)))
  obtain ⟨δ,hδ,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  let J := H ∘ radialIn u
  have hc : ContinuousOn J (Ioo 0 δ) :=
    fun t ht => ((hi ht).2.2.2.continuousAt.comp hg.continuousAt).continuousWithinAt
  refine ⟨J '' Ioo 0 δ,isPreconnected_Ioo.image J hc,?_,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact b.inner (hi ht).1
  · have Ht : Tendsto J (𝓝[>] 0) (𝓝 (H u)) := (b.hol _ hu.1).continuousAt.tendsto.comp hl
    apply mem_closure_of_tendsto Ht
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact mem_image_of_mem J ht
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨hz,hd,hy,_⟩ := hi ht
    have hn := h.away (point_spec p (band_punctured b.pos hz)).1 hd
    change outerPoint K f (H (radialIn u t)) ∈ _
    rw [b.eq hz,collarMap,(point_inside p hn).2]
    exact hy

/-- An invariant shrinking approach determines the only radial access in
the exterior coordinate of the small continuum. -/
theorem unique_access (h : Restriction F D K) (p : OuterMap K f)
    (hx : x ≠ 0) (he : F x = x) {A : ℕ → Set ℂ} (ha : ShrinkingApproach K A x)
    (ht : ∀ i, ∃ j, MapsTo F (A j) (A i)) :
    ∃! u, u ∈ accesses K f x := by
  obtain ⟨H,r,b⟩ := make_collar h p
  obtain ⟨n,e⟩ := expands h p b
  obtain ⟨w,hw,hf⟩ := fixed_approach p b h.symmetric hx ha ht
  have hl := short_singleton b e hw.1 hf (short_accesses p h.symmetric ha.target hx hw)
    (access_maps h p b ha.target he)
  exact ⟨w, hw, hl⟩

theorem nondividing (h : Restriction F D K) (p : OuterMap K f)
    (hx : x ≠ 0) (he : F x = x) {A : ℕ → Set ℂ} (ha : ShrinkingApproach K A x)
    (ht : ∀ i, ∃ j, MapsTo F (A j) (A i)) :
    IsConnected (K \ {x}) := by
  obtain ⟨w,hw,hl⟩ := unique_access h p hx he ha ht
  exact nondividing_access p hw.1 hw.2 (fun _ hu hv => hl _ ⟨hu,hv⟩)

open LeanLibrary.MandelbrotConnected

theorem nondividing_of_curve (h : Restriction F D K) (hk : FullContinuum K)
    (hx : x ∈ K) (hn : x ≠ 0) (he : F x = x)
    {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ioi 0)) (ho : MapsTo γ (Ioi 0) Kᶜ)
    (hl : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 x)) {d : ℝ} (hd : 0 < d)
    (hf : ∀ t : ℝ, 0 < t → F (γ t) = γ (d*t)) :
    IsConnected (K \ {x}) := by
  obtain ⟨f,p⟩ := outer_map_exists hk
  obtain ⟨hp,ha,ht⟩ := thin_data
  let A := fun i => γ '' Ioo 0 (thinLevel i)
  have he' : ShrinkingApproach K A x := by
    refine ⟨hx,fun i => (isConnected_Ioo (hp i)).image _ (hc.mono Ioo_subset_Ioi_self),
      fun i => ?_,fun i j hij => image_mono (Ioo_subset_Ioo_right (ha hij)),?_⟩
    · rintro _ ⟨t,hm,rfl⟩
      exact ho hm.1
    · intro U hU
      obtain ⟨ε,hε,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl hU)
      obtain ⟨i,hi'⟩ := (ht.eventually (gt_mem_nhds hε)).exists
      exact ⟨i,image_subset_iff.mpr ((Ioo_subset_Ioo_right (le_of_lt hi')).trans hi)⟩
  refine nondividing h p hn he he' (fun i => ?_)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (div_pos (hp i) hd))).exists
  refine ⟨j,?_⟩
  rintro _ ⟨t,hm,rfl⟩
  rw [hf t hm.1]
  exact ⟨d*t, ⟨mul_pos hd hm.1, (lt_div_iff₀' hd).mp (hm.2.trans hj)⟩,rfl⟩

end LeanLibrary.SatelliteSimplicity
