module

public import LeanLibrary.ComplexDynamics.Schleicher.Local

/-! Unrestricted convergence in the exterior disk and control of the
impressions of nearby parameter rays. -/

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

/-- All approach directions inside the punctured disk are allowed.
The plane coordinate is the reciprocal of the exterior uniformization. -/
def impression (u : ℂ) : Set ℂ :=
  {y | ClusterPt y (map mandelPoint (𝓝[puncturedBall] u))}

theorem radial_limit (u : ℂ) : Tendsto (radiusPoint u) (𝓝[>] 0) (𝓝 u) := by
  have hc : Continuous (radiusPoint u) := by unfold radiusPoint; fun_prop
  simpa [radiusPoint] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem collar_height (hu : ‖u‖ = 1) :
    Tendsto parameterHeight (map mandelPoint (𝓝[puncturedBall] u)) (𝓝 0) := by
  have hh : ContinuousAt (fun z : ℂ => -Real.log ‖z‖) u :=
    (continuous_norm.continuousAt.log (by simp [hu])).neg
  apply tendsto_map'_iff.mpr
  have ht := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := puncturedBall))
  simp only [hu,Real.log_one,neg_zero] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hz => (mandel_height hz).symm)

theorem impression_member (hu : ‖u‖ = 1) (hy : y ∈ impression u) : y ∈ mandelbrotSet := by
  have he : ClusterPt (parameterHeight y) (𝓝 0) :=
    ClusterPt.map hy continuous_parameter_height.continuousAt (collar_height hu)
  have : (𝓝 (parameterHeight y) ⊓ 𝓝 0).NeBot := he
  exact (height_membership y).mp (tendsto_nhds_unique
    (show Tendsto id (𝓝 (parameterHeight y) ⊓ 𝓝 0) (𝓝 (parameterHeight y)) from inf_le_left)
    (show Tendsto id (𝓝 (parameterHeight y) ⊓ 𝓝 0) (𝓝 0) from inf_le_right))

private theorem normalize_radius (hu : ‖u‖ = 1) (t : ℝ) :
    radiusPoint u t / (‖radiusPoint u t‖ : ℂ) = u := by
  have hn : ‖radiusPoint u t‖ = Real.exp (-t) := by
    rw [radiusPoint,norm_mul,hu,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hn,radiusPoint,mul_div_cancel_right₀ _ (by exact_mod_cast (Real.exp_pos (-t)).ne')]

private theorem avoid_trace (hv : ‖v‖ = 1) (hl : ParameterLands v r)
    (hz : z ∈ puncturedBall) (h : z / (‖z‖ : ℂ) ≠ v) : mandelPoint z ∉ closedTrace v r := by
  rintro (he | ⟨t,ht,he⟩)
  · exact mandel_maps hz (he.symm ▸ tip_member hv hl)
  · have hh := congrArg CriticalCoordinate.parameterCoord he
    rw [parameterRay,mandel_right (ray_arg hv ht).1,mandel_right hz] at hh
    exact h (hh ▸ normalize_radius hv t)

private theorem avoid_line (hu : ‖u‖ = 1) (hB : Line B)
    (hx : ∀ x, ParameterLands u x → x ∉ B) :
    ∀ᶠ z in 𝓝[puncturedBall] u, mandelPoint z ∉ B := by
  obtain ⟨a,b,r,s,J,_,ha,hb,hj,rfl⟩ := hB
  have ha' : u ≠ direction a := by
    rintro rfl
    exact hx _ ha (Or.inl (Or.inl (Or.inl rfl)))
  have hb' : u ≠ direction b := by
    rintro rfl
    exact hx _ hb (Or.inl (Or.inr (Or.inl rfl)))
  have hh : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 u) (𝓝 u) := by
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) u :=
      continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
        (by simp [hu])
    simpa [hu] using hc.tendsto
  have hj' : J ⊆ mandelbrotSet := by
    rcases hj with ⟨_,rfl⟩ | ⟨f,_,_,h₀,h₁,hi,rfl⟩
    · exact singleton_subset_iff.mpr (tip_member (direction_norm _) ha)
    rintro _ ⟨t,rfl⟩
    by_cases h0 : t = 0
    · rw [h0,h₀]; exact tip_member (direction_norm _) ha
    by_cases h1 : t = 1
    · rw [h1,h₁]; exact tip_member (direction_norm _) hb
    exact interior_subset (hi _ h0 h1)
  filter_upwards [eventually_mem_nhdsWithin,
    (hh.eventually_ne ha').filter_mono nhdsWithin_le_nhds,
    (hh.eventually_ne hb').filter_mono nhdsWithin_le_nhds] with z hz ha' hb'
  rintro ((hr | hs) | hj)
  · exact avoid_trace (direction_norm _) ha hz ha' hr
  · exact avoid_trace (direction_norm _) hb hz hb' hs
  · exact mandel_maps hz (hj' hj)

private theorem on_landing_side (hu : ‖u‖ = 1) (hl : x ∈ impression u)
    (hB : Line B) (hx : x ∉ B) (ha : ∀ z, ParameterLands u z → z ∉ B) :
    ∀ᶠ z in 𝓝[puncturedBall] u, mandelPoint z ∈ connectedComponentIn Bᶜ x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (show mandelPoint ⁻¹' Bᶜ ∈ 𝓝[puncturedBall] u from avoid_line hu hB ha)
  let R := min ε 1
  have hr : 0 < R := lt_min hε one_pos
  let A := ball u R ∩ unitBall
  have hi : A ⊆ puncturedBall := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hz',?_⟩
    rintro (rfl : z = 0)
    have hh := mem_ball.mp hz
    rw [dist_zero_left,hu] at hh
    exact (min_le_right ε 1).not_gt hh
  have hs : MapsTo mandelPoint A Bᶜ :=
    fun z hz => he ⟨ball_subset_ball (min_le_left _ _) hz.1,hi hz⟩
  have hconn : IsPreconnected (mandelPoint '' A) :=
    ((convex_ball u R).inter (convex_ball (0:ℂ) 1)).isPreconnected.image _
      (fun z hz => (mandel_regular (hi hz)).1.continuousAt.continuousWithinAt)
  have ho : IsOpen (connectedComponentIn Bᶜ x) := hB.closed.isOpen_compl.connectedComponentIn
  have hm := clusterPt_iff_frequently.mp hl _ (ho.mem_nhds (mem_connectedComponentIn hx))
  have hs' : ∀ᶠ z in 𝓝[puncturedBall] u, z ∈ A := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hr)] with z hz hz'
    exact ⟨hz',hz.1⟩
  obtain ⟨w,h₂,ht'⟩ := ((frequently_map.mp hm).and_eventually hs').exists
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hr)] with z hz hz'
  rw [connectedComponentIn_eq h₂]
  exact hconn.subset_connectedComponentIn
    (mem_image_of_mem _ ht') hs.image_subset (mem_image_of_mem _ ⟨hz',hz.1⟩)

theorem radial_within (hu : ‖u‖ = 1) :
    Tendsto (radiusPoint u) (𝓝[>] 0) (𝓝[puncturedBall] u) :=
  tendsto_nhdsWithin_iff.mpr ⟨radial_limit u,
    eventually_mem_nhdsWithin.mono fun _ ht => (ray_arg hu ht).1⟩

theorem landing_in_impression (hu : ‖u‖ = 1) (hl : ParameterLands u x) :
    x ∈ impression u :=
  ClusterPt.mono (hl.mapClusterPt) (by
    change map (mandelPoint ∘ radiusPoint u) _ ≤ _
    rw [← map_map]
    exact Filter.map_mono (radial_within hu))

/-- Even before triviality, the entire impression of a landing ray
is in the same rational fiber as its radial limit. -/
theorem impression_subset_fiber (hu : ‖u‖ = 1) (hl : ParameterLands u x) :
    impression u ⊆ fiber x := by
  intro y hy
  refine ⟨impression_member hu hy,?_⟩
  rintro ⟨B,hB,hx,hy',hn⟩
  have ha (z : ℂ) (hz : ParameterLands u z) : z ∉ B :=
    (tendsto_nhds_unique hl hz) ▸ hx
  exact cut_excludes (cut_edge hB.closed) hy' hn
    (ClusterPt.mem_closure_of_mem hy _ (mem_map.mpr
      (on_landing_side hu (landing_in_impression hu hl) hB hx ha)))

private theorem low_escape (hu : ‖u‖ = 1) :
    greenBody 1 ∈ map mandelPoint (𝓝[puncturedBall] u) :=
  (collar_height hu).eventually (ge_mem_nhds zero_lt_one)

theorem impression_nonempty (hu : ‖u‖ = 1) : (impression u).Nonempty := by
  have : (𝓝[puncturedBall] u).NeBot := (radial_within hu).neBot
  obtain ⟨x,_,hx⟩ := (compact_body zero_le_one).exists_clusterPt
    (le_principal_iff.mpr (low_escape hu))
  exact ⟨x,hx⟩

/-- At a direction with no radial limit, no separator uses that ray.
Thus in all cases the impression is contained in a single fiber. -/
theorem one_fiber (hu : ‖u‖ = 1) : ∃ x ∈ impression u, impression u ⊆ fiber x := by
  by_cases h : ∃ x, ParameterLands u x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,landing_in_impression hu hx,impression_subset_fiber hu hx⟩
  obtain ⟨x,hx⟩ := impression_nonempty hu
  refine ⟨x,hx,fun y hy => ⟨impression_member hu hy,?_⟩⟩
  rintro ⟨B,hB,hx',hy',hn⟩
  exact cut_excludes (cut_edge hB.closed) hy' hn
    (ClusterPt.mem_closure_of_mem hy _ (mem_map.mpr
      (on_landing_side hu hx hB hx' fun z hz => (h ⟨z,hz⟩).elim)))

theorem exterior_limit (hu : ‖u‖ = 1) (hi : impression u ⊆ {x}) :
    Tendsto mandelPoint (𝓝[puncturedBall] u) (𝓝 x) := by
  let F := map mandelPoint (𝓝[puncturedBall] u)
  change F ≤ 𝓝 x
  intro U hU
  obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp hU
  suffices hh : V ∈ F from mem_of_superset hh hv
  by_contra hn
  have : (F ⊓ 𝓟 Vᶜ).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp (show ¬ ∀ᶠ t in F, t ∈ V from hn))
  have hs : F ⊓ 𝓟 Vᶜ ≤ 𝓟 (greenBody 1 \ V) :=
    le_principal_iff.mpr (inter_mem (mem_inf_of_left (low_escape hu))
      (mem_inf_of_right (mem_principal_self _)))
  obtain ⟨y,hy,hy'⟩ := ((compact_body zero_le_one).diff ho).exists_clusterPt hs
  have he : y = x := hi (hy'.mono inf_le_left)
  exact hy.2 (he.symm ▸ hx)

/-- The estimate is simultaneous over all points of each impression.
The nearby rays need not land. -/
theorem nearby_impressions (hu : ‖u‖ = 1) (hi : impression u ⊆ {x})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, impression v ⊆ ball x ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.tendsto_nhdsWithin_nhds.mp (exterior_limit hu hi)
    (ε/2) (half_pos hε)
  filter_upwards [ball_mem_nhds u hδ] with v hv
  intro y hy
  have hh : ball x (ε/2) ∈ map mandelPoint (𝓝[puncturedBall] v) := by
    apply mem_map.mpr
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hv)] with z hz hz'
    exact ht hz hz'
  exact closedBall_subset_ball (half_lt_self hε) (closure_ball_subset_closedBall
    (ClusterPt.mem_closure_of_mem hy _ hh))

theorem trivial_fiber_landing (hu : ‖u‖ = 1) (hl : ParameterLands u x) (hf : fiber x ⊆ {x}) :
    impression u = {x} ∧ Tendsto mandelPoint (𝓝[puncturedBall] u) (𝓝 x) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 u, impression v ⊆ ball x ε := by
  have hs := (impression_subset_fiber hu hl).trans hf
  exact ⟨Subset.antisymm hs (singleton_subset_iff.mpr (landing_in_impression hu hl)),
    exterior_limit hu hs, fun _ h => nearby_impressions hu hs h⟩

end LeanLibrary.Schleicher
