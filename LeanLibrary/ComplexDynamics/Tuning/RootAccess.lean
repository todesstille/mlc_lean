module

public import LeanLibrary.ComplexDynamics.Tuning.AccessFibers

/-! First return at the root of a marked wake. -/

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

theorem central_access (hw : WakeData α β m w) (hs : StraightensTo α β m w c d)
    (hd : d ∈ mainCardioid) (hn : 0 < n) (hu : u ∈ returnAngles α β m n)
    (hl : landsAt c u z) (hf : (quadraticMap c)^[m+1] z = z) :
    u ∈ ({direction α,direction β} : Set ℂ) := by
  obtain ⟨_,hJ⟩ := seed_exists hw
  obtain ⟨g,hg⟩ := uniformization_closed hJ.cardioid.target
  have hp := hg.inside.locus_subset hd
  have hq := hs.hyperbolic_source hp
  have hc : c ≠ w := fun he => hJ.front.2 (he ▸ locus_interior _ hq)
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := hs.resolve_left fun he => hc he.1
  obtain ⟨A,hA⟩ := access_map_exists M (hyperbolic_model hq) (hyperbolic_model hp) hH.topological
  have ht := hA.tip hu.2 hl
  have he := lands_forward hA.source.parameter hu.1.1 hl (m+1) (scale_tendsto _)
  rw [hf] at he
  have ht' := (hA.tip (shifted_cantor hu.2) he).2
  rw [hA.step u hu.2] at ht'
  have ha := hA.periodic hu
  have hh := no_pair_in_cardioid hd hn ha (LeanLibrary.RootRaySpecialization.square_period ha)
    ⟨_,ht.2,ht'⟩
  exact (hA.anchor_iff hw hH hu.2).mp (one_direction.2 _ ha.1 hh.symm)

/-- There are lifts of interior cardioid parameters arbitrarily near the root. -/
theorem frequent_central (hw : WakeData α β m w) :
    ∃ᶠ c in 𝓝[mandelbrotSet] w, ∃ d ∈ mainCardioid, StraightensTo α β m w c d := by
  obtain ⟨J,hJ⟩ := seed_exists hw
  have hq : (1/4:ℂ) ∈ closure mainCardioid :=
    closed_cardioid_image.subset ⟨1,by simp [closedDisk],at_cusp⟩
  apply frequently_nhdsWithin_iff.mpr
  rw [frequently_iff]
  intro U hU
  obtain ⟨d,hd,hi⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually
    (cusp_inverse hw hU)).exists
  obtain ⟨c,hc,_⟩ := component_unique hw hJ.cardioid.target (subset_closure hd)
  obtain ⟨g,hg⟩ := uniformization_closed hJ.cardioid.target
  exact ⟨c,hi hc,⟨d,hd,hc⟩,interior_subset
    (locus_interior _ (hc.hyperbolic_source (hg.inside.locus_subset hd)))⟩

/-- At the root, a periodic direction in the Cantor set cannot land
at a repelling fixed point of the return. -/
theorem root_access_exclusion (hw : WakeData α β m w) (hn : 0 < n)
    (hu : u ∈ returnAngles α β m n) (hl : landsAt w u z)
    (hf : (quadraticMap w)^[m+1] z = z) (hr : 1 < ‖value (m+1) (w,z)‖) : False := by
  have hr' : 1 < ‖deriv ((quadraticMap w)^[(m+1)*n]) z‖ := by
    have hh := ((differentiable_quadraticMap w).iterate (m+1) z).hasDerivAt
    rw [iterate_mul,(hh.iterate z hf n).deriv,norm_pow]
    exact one_lt_pow₀ hr hn.ne'
  obtain ⟨F,hF,_⟩ := LeanLibrary.AnalyticLanding.landing_branch
    (parabolic_in_set (root_portrait hw).1) hu.1.1 (Nat.mul_pos (Nat.succ_pos m) hn)
    hu.1.2 hl hr'
  have ht : Tendsto (fun c => (c,(quadraticMap c)^[m+1] (F c))) (𝓝 w) (𝓝 (w,z)) := by
    have h₀ : Tendsto (fun c => (c,F c)) (𝓝 w) (𝓝 (w,z)) :=
      tendsto_id.prodMk_nhds (hF.center ▸ hF.analytic.continuousAt.tendsto)
    have hi := (joint_continuity (m+1)).1.continuousAt.tendsto.comp h₀
    exact tendsto_id.prodMk_nhds (hf ▸ hi)
  have he : ∀ᶠ c in 𝓝 w, (quadraticMap c)^[m+1] (F c) = F c := by
    filter_upwards [ht.eventually hF.unique,hF.fixed] with c hd hc
    apply Eq.symm
    apply hd
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,hc]
  obtain ⟨c,⟨d,hd,hc⟩,hl',hf'⟩ := ((frequent_central hw).and_eventually
    (hF.landing.and (he.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨x,hx⟩ := (root_portrait hw).2
  have heq : z = x := by
    rcases central_access hw hc hd hn hu hl' hf' with ha|hb
    · exact landing_unique hl ((show u = direction α from ha).symm ▸ hx.landing.left.landing)
    · exact landing_unique hl ((show u = direction β from hb).symm ▸ hx.landing.right.landing)
  rw [heq,(root_time hw hx).2.2,norm_one] at hr
  exact lt_irrefl _ hr

end LeanLibrary.Tuning
