module

public import LeanLibrary.ComplexDynamics.Tuning.AccessPrecision

/-! One angular map for the entire wake, including every hyperbolic and noncusp parabolic target. -/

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

theorem hyperbolic_model (hc : c ∈ locus n) : RayModel c (seriesAt c) := by
  have ha := hyperbolic_trace hc
  have hs := separated_of_attracting hc
  refine ⟨interior_subset (locus_interior n hc),ha,
    separated_tails ha.chart.toExternalSeries hs,?_⟩
  intro hi
  have hh := boundary_iterate (boundary_eq_julia c) 1 hi
  obtain ⟨R,hr,hf⟩ := hs
  apply hf _ hh 0
  simpa [quadraticMap] using hr

theorem StraightensTo.hyperbolic_source
    (he : StraightensTo α β m w c d) (hd : d ∈ locus n) :
    c ∈ locus ((m+1)*n) := by
  have hn : c ≠ w := fun hh => (neutral_boundary one_pos norm_one cusp_label).2
    ((he.cusp.mpr hh) ▸ locus_interior _ hd)
  obtain ⟨z,hz⟩ := hd
  have ht : value n (d,z) ∈ closedDisk := mem_closedBall_zero_iff.mpr hz.attracting.le
  obtain ⟨a,ha,ha'⟩ := he.lift_label hn hz.pos ht ⟨z,hz.period,rfl⟩
  exact ⟨a,Nat.mul_pos (Nat.succ_pos m) hz.pos,ha,by rw [ha']; exact hz.attracting⟩

theorem AccessMap.replace {B : ℂ → ℂ} (h : AccessMap α β m c d H A)
    (he : EqOn A B (angularCantor α β m)) : AccessMap α β m c d H B := by
  refine ⟨h.source,h.target,fun u hu => ?_,fun u hu => ?_,fun u hu => ?_⟩
  · rw [← he hu]; exact h.limit _ hu
  · rw [← he hu]; exact h.landing _ hu
  · rw [← he (shifted_cantor hu),← he hu,h.step _ hu]

/-- A witness exists for every marked sector. Tune its own root into
itself to obtain a nontrivial parabolic instance. -/
theorem reference_access (hw : WakeData α β m w) :
    ∃ c U H A, Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) w H ∧
      AccessMap α β m c w H A := by
  have hp := (root_portrait hw).1
  obtain ⟨c,hc,_⟩ := parabolic_tuning hw hp
  have hn : c ≠ w := by
    intro he
    have hh := hc.cusp.mpr he
    rw [hh] at hp
    exact (wake_long hw).ne ((least_return hp).unique (least_return cusp_formal)).symm
  obtain ⟨_,U,_,_,H,A,_,hH,hA⟩ := hc.parabolic_access_map hw hn hp
  exact ⟨c,U,H,A,hH,hA⟩

theorem AccessMap.common (hw : WakeData α β m w)
    (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (h : AccessMap α β m c d H A)
    {a b : ℂ} {W : Set ℂ} {G : ℂ ≃ₜ ℂ}
    (M : Geometry a α β m x y W D V)
    (hg : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) W) b G)
    (ha : RayModel a (seriesAt a)) (hb : RayModel b (seriesAt b)) :
    AccessMap α β m a b G A := by
  obtain ⟨B,hB⟩ := access_map_exists M ha hb hg.topological
  exact hB.replace (fun _ hu => hB.identification hw hg h hh hu)

/-- The projections are identified pointwise on the angular set.
Outside it the auxiliary functions have no prescribed values. -/
theorem canonical_access (hw : WakeData α β m w) :
    ∃ A : ℂ → ℂ,
      (∀ u ∈ angularCantor α β m, ‖A u‖ = 1 ∧ A (squareIter (m+1) u) = (A u)^2) ∧
      (∀ k : ℕ, 0 < k → BijOn A (returnAngles α β m k \ {direction β})
        (↑(directions k) : Set ℂ)) ∧
      (∀ u ∈ angularCantor α β m, (Injective fun i => squareIter i u) →
        avoidsAnchor (A u) ∧ ∀ v ∈ angularCantor α β m, A u = A v → u = v) ∧
      (∀ c d : ℂ, ∀ U D V x y H, Geometry c α β m x y U D V →
        Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H →
        RayModel c (seriesAt c) → RayModel d (seriesAt d) → AccessMap α β m c d H A) := by
  obtain ⟨_,_,_,A,hh,h⟩ := reference_access hw
  refine ⟨A,fun u hu => ⟨h.unit hu,h.step _ hu⟩,fun _ hn => h.periodic_grid hw hh hn,?_,?_⟩
  · intro u hu hi
    have hn := h.aperiodic hw hh hu hi
    exact ⟨hn,fun v hv he => h.decode hw hh h hh hu hv he hn⟩
  intro c d U D V x y H M hg hc hd
  exact h.common hw hh M hg hc hd

/-- Every hyperbolic parameter and every noncusp parabolic parameter
has an actual hybrid chart with the common angular marking. -/
theorem marked_tuning (hw : WakeData α β m w) :
    ∃ A : ℂ → ℂ, ∀ d : ℂ, d ≠ 1/4 → (∃ n, d ∈ locus n ∨ Parabolic n d) →
      ∃ c : ℂ, (∀ a, StraightensTo α β m w a d ↔ a = c) ∧
        ∃ U H, Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H ∧
          AccessMap α β m c d H A := by
  obtain ⟨A,_,_,_,h⟩ := canonical_access hw
  refine ⟨A,?_⟩
  rintro d hn ⟨n,hd⟩
  have he : ∃! c, StraightensTo α β m w c d := by
    rcases hd with hd|hd
    · exact component_unique hw (show IsComponent n (region n d) from ⟨d,hd,rfl⟩)
        (subset_closure (mem_connectedComponentIn hd))
    exact parabolic_tuning hw hd
  obtain ⟨c,hc,hu⟩ := he
  refine ⟨c,fun a => ⟨hu a,fun he => he.symm ▸ hc⟩,?_⟩
  obtain ⟨_,_,_,U,_,_,M,H,hH⟩ := hc.resolve_left fun he => hn he.2
  refine ⟨U,H,hH,?_⟩
  rcases hd with hd|hd
  · exact h c d _ _ _ _ _ _ M hH (hyperbolic_model (hc.hyperbolic_source hd))
      (hyperbolic_model hd)
  obtain ⟨_,hs⟩ := seed_exists hw
  obtain ⟨_,hr,_⟩ := hs.parabolic_lift hd hc
  exact h c d _ _ _ _ _ _ M hH (parabolic_model hr.2.2) (parabolic_model hd)

end LeanLibrary.Tuning
