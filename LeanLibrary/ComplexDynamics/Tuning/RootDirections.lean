module

public import LeanLibrary.ComplexDynamics.Tuning.RepellingRays

/-! Periodic access at the second fixed point and divergence of ray periods at a root. -/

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


/-- A periodic access at every repelling periodic point. The given p need
not be the least point period. -/
theorem repelling_periodic_access (h : ExteriorChart c g) (hp : 0 < p)
    (hx : (quadraticMap c)^[p] x = x) (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) :
    ∃ q, 0 < q ∧ ∃ u, periodicDirection (p*q) u ∧ Lands g u x := by
  obtain ⟨q,hq,hl⟩ := uniform_repelling_ray hp (half_pos (Real.log_pos hr))
  obtain ⟨u,hu,he,hl⟩ := hl h hx (half_lt_self (Real.log_pos hr))
  exact ⟨q,hq,u,⟨hu,he⟩,hl⟩

/-- The entire fixed-point access cycle, with no postcritical condition. -/
theorem repelling_fixed_access (h : ExteriorChart c g) (hc : c ∈ mandelbrotSet)
    (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    ∃ u : ℂ, ∃ p : ℕ, 0 < p ∧ exactDirection p u ∧ Lands g u x ∧
      allAccess g x = FixedRayCycle.angularOrbit p u := by
  obtain ⟨q,hq,u,hu,hl⟩ := repelling_periodic_access h one_pos (by rwa [iterate_one])
    (by rwa [iterate_one])
  obtain ⟨p,hp,hp'⟩ := least_ray_period ⟨_,Nat.mul_pos one_pos hq,hu⟩
  exact ⟨u,p,hp,hp',hl,one_access_cycle hc h hx (repelling_fixed hx hr).2 hp hp'.1 hl⟩

theorem OtherFixed.parameter (h : OtherFixed α β m c z) : c ∈ mandelbrotSet := by
  obtain ⟨_,_,_,_,_,M,_⟩ := h
  exact M.marked.gap.landing.parameter

theorem OtherFixed.fixed (h : OtherFixed α β m c z) : (quadraticMap c)^[m+1] z = z := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := h
  exact he

theorem OtherFixed.periodic_access (h : OtherFixed α β m c z) (hr : 1 < ‖value (m+1) (c,z)‖) :
    ∃ q, 0 < q ∧ ∃ u, periodicDirection ((m+1)*q) u ∧ landsAt c u z :=
  repelling_periodic_access (chosen_chart h.parameter) (Nat.succ_pos _) h.fixed hr

theorem OtherFixed.not_fixed_angle (h : OtherFixed α β m c z) (hw : WakeData α β m w)
    (hu : ‖u‖ = 1) (hl : landsAt c u z) : squareIter (m+1) u ≠ u := by
  obtain ⟨x,y,U,D,V,M,hz,hn,hf⟩ := h
  have ha := M.marked.gap.landing
  have hi := trapped_access M ha.parameter hz (u := u) ⟨hu,hl⟩
    (fun i => by rw [((show IsFixedPt _ _ from hf).iterate i).eq]; exact hn)
  obtain ⟨_,_,_,A,hh,hA⟩ := reference_access hw
  intro he
  have hs := hA.step u hi
  rw [he,sq] at hs
  have hn' := norm_ne_zero_iff.mp ((hA.unit hi).trans_ne one_ne_zero)
  have he' : A u = 1 := mul_left_cancel₀ hn' (hs.symm.trans (mul_one _).symm)
  rcases (hA.anchor_iff hw hh hi).mp he' with h|h
  · exact hn (landing_unique (show Lands _ (DynamicalRays.direction α) _ from h ▸ hl)
      ha.left.landing)
  · exact hn (landing_unique (show Lands _ (DynamicalRays.direction β) _ from
      (show u = _ from h) ▸ hl) ha.right.landing)

theorem root_excludes_direction (hw : WakeData α β m w) (hp : 0 < p)
    (hu : periodicDirection p u) :
    ∀ᶠ c in 𝓝 w, ∀ z, OtherFixed α β m c z → ¬ landsAt c u z := by
  by_cases he : squareIter (m+1) u = u
  · exact .of_forall fun _ _ h hl => h.not_fixed_angle hw hu.1 hl he
  have hpar := (root_portrait hw).1
  have hc := parabolic_in_set hpar
  obtain ⟨x,_,hl,hf,_,hr⟩ := periodic_landing (chosen_chart hc) hu.1 hp hu.2
  have hn (k : ℕ) (hz : UnitTime w x k) : False :=
    he ((parabolic_all_angles hpar hz).2.2.2 u ⟨hu.1,hl⟩).1.2
  have hr' := hr.resolve_right (fun h => hn p ⟨hp,hf,h⟩)
  apply root_specialization hw
  intro z hz
  have hx : z ≠ x := by rintro rfl; exact hn _ hz
  have hd := half_pos (dist_pos.mpr hx)
  have ht := eventually_nhdsWithin_iff.mp (stable_landing hc hu.1 hp hu.2 hl hr' hd)
  filter_upwards [prod_mem_nhds ht (ball_mem_nhds z hd)] with a ha h hl'
  have ha' := mem_ball.mp (ha.1 h.parameter _ hl')
  have hb' := mem_ball.mp ha.2
  linarith [dist_triangle_left z x a.2,dist_pos.mpr hx]

/-- At the root, all periodic directions of bounded period are excluded
simultaneously, uniformly in the choice of nonvertex fixed point. -/
theorem root_excludes_period (hw : WakeData α β m w) (hp : 0 < p) :
    ∀ᶠ c in 𝓝 w, ∀ z, OtherFixed α β m c z → ∀ u, periodicDirection p u → ¬ landsAt c u z := by
  have ht := (eventually_all_finset (directions p)).mpr
    (fun u hu => root_excludes_direction hw hp ((mem_directions hp).mp hu))
  exact ht.mono fun _ h _ hz u hu => h u ((mem_directions hp).mpr hu) _ hz

end LeanLibrary.Tuning
