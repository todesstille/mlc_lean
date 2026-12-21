module

public import LeanLibrary.ComplexDynamics.Tuning.ChartNormalization

/-! Exterior approach and transfer of individual landing rays without a global ray model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
open LeanLibrary.EdgeFibers LeanLibrary.FourRayTips LeanLibrary.FourRayReturn
open LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnLocus
open LeanLibrary.RoomSeparation LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.RayReciprocity LeanLibrary.SectorCoordinates
open LeanLibrary.MinimumArc LeanLibrary.DistinctLandingDensity
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open LeanLibrary.HyperbolicLanding LeanLibrary.BoundaryExtension

open LeanLibrary.PeriodicPointAccess LeanLibrary.AnalyticLanding LeanLibrary.RayPersistence
open LeanLibrary.CardioidPortrait LeanLibrary.DividingFixedPoint LeanLibrary.ParabolicRayPeriod
open LeanLibrary.BlockRotation LeanLibrary.RayReturn LeanLibrary.ReturnMembership
open LeanLibrary.ExternalPotential LeanLibrary.ReturnFilledSet LeanLibrary.ClosedReturnMap
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimaryRayPeriod


open LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
variable {p q : ℕ} {ε : ℝ}

open LeanLibrary.ExternalInfinity LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap
open LeanLibrary.RadialAccess LeanLibrary.CircularCuts LeanLibrary.DiskRadical
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open scoped ComplexOrder

/-- Every cluster direction of the inverse chart along a landing path
gives a genuine radial access, even if other rays fail to land. -/
theorem path_cluster (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g)
    (hx : x ∈ filled c) (hf : MapsTo f (Ioi 0) (outside c))
    (hf' : ContinuousOn f (Ioi 0)) (hl : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hu : u ∈ endPoints (diskCoord g ∘ f)) : u ∈ allAccess g x := by
  obtain ⟨t,hp,hs,he⟩ := sample_endpoint hu
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hs,show ∀ᶠ n in atTop, t n ∈ Ioi 0 from .of_forall hp⟩
  have ha := lift_approach h hx (b := f ∘ t) (fun n => hf (hp n)) (hl.comp ht)
  have hn : ‖u‖ = 1 := by
    have hh := ha.limit.neg.rexp
    rw [neg_zero,Real.exp_zero] at hh
    exact tendsto_nhds_unique he.norm (hh.congr fun n => (depth_radius (ha.domain n)).symm)
  obtain ⟨F,hF,hE⟩ := exterior_normalization hc h
  have hb : OuterApproach (outerPoint (filled c) F) u x := by
    intro ε hε
    obtain ⟨s,hpos,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl (ball_mem_nhds x hε))
    have hi : Ioo (0:ℝ) s ⊆ Ioi 0 := fun _ hz => hz.1
    refine ⟨(diskCoord g ∘ f) '' Ioo 0 s, isPreconnected_Ioo.image _
      (((coord_analytic h).continuousOn.comp hf' hf).mono hi),?_,?_,?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact (coord_maps h (hf ha.1)).1
    · exact mem_closure_of_tendsto he ((ht.eventually (Ioo_mem_nhdsGT hpos)).mono
        fun n hn => mem_image_of_mem _ hn)
    · rintro _ ⟨a,ha,rfl⟩
      rw [comp_apply,hE (coord_maps h (hf ha.1)),(inverse_on h).2 (hf ha.1)]
      exact hsmall ha
  have ht' : Tendsto (fun r : ℝ => 1 - Real.exp (-r)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).neg.rexp.const_sub 1
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  refine ⟨hn,((radial_of_approach hF hn hb).comp ht').congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [comp_apply,radialIn,sub_sub_cancel,mul_comm _ u]
  exact hE (ray_arg hn hr).1

theorem path_access (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g)
    (hx : x ∈ filled c) (hn : ∀ n : ℕ, (quadraticMap c)^[n+1] x ≠ 0)
    (hf : MapsTo f (Ioi 0) (outside c)) (hf' : ContinuousOn f (Ioi 0))
    (hl : Tendsto f (𝓝[>] 0) (𝓝 x)) :
    ∃ u ∈ allAccess g x, Tendsto (diskCoord g ∘ f) (𝓝[>] 0) (𝓝 u) := by
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), (diskCoord g ∘ f) t ∈ closedBall (0:ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact ball_subset_closedBall (coord_maps h (hf hp)).1
  have he (v : ℂ) (hv : v ∈ endPoints (diskCoord g ∘ f)) : RayEnd c g v x := by
    have hh := path_cluster hc h hx hf hf' hl hv
    exact ⟨h,hh.1,hh.2⟩
  suffices (endPoints (diskCoord g ∘ f)).Subsingleton by
    obtain ⟨u,hu,hu'⟩ := converges_of_subsingleton (isCompact_closedBall _ _) hb this
    exact ⟨u,path_cluster hc h hx hf hf' hl hu,hu'⟩
  refine expanding_endpoints ((coord_analytic h).continuousOn.comp hf' hf) hb
    (fun _ hu => (he _ hu).unit) ?_
  intro n a ha b hb'
  have he' (v : ℂ) (hv : v ∈ endPoints (diskCoord g ∘ f)) :=
    next_end (ray_after (ray_after (he _ hv) hc n) hc 1)
  have hn' := hn n
  rw [iterate_succ_apply'] at hn'
  exact no_opposite_access h hn' _ ⟨(he' _ ha).unit,(he' _ ha).landing⟩ _
    ⟨(he' _ hb').unit,(he' _ hb').landing⟩

theorem path_transfer (hc : c ∈ mandelbrotSet) (hd : d ∈ mandelbrotSet)
    (h : Straightens ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hz : z ∈ trapped c (m+1) U) (hn : ∀ n : ℕ, (quadraticMap d)^[n+1] (H z) ≠ 0)
    (hu : u ∈ allAccess (seriesAt c) z) :
    ∃ v ∈ allAccess (seriesAt d) (H z), AccessImage c d H u v := by
  have he := chosen_chart hc
  exact path_access hd (chosen_chart hd) (h.filled_image ▸ mem_image_of_mem H hz) hn
    (fun _ ht => image_outside h (he.bijective.mapsTo (ray_arg hu.1 ht).1))
    (H.continuous.comp_continuousOn (ray_continuous_on he.toExternalSeries
      fun _ ht => (ray_arg hu.1 ht).1)) ((H.continuous.tendsto z).comp hu.2)

end LeanLibrary.Tuning
