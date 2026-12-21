module

public import LeanLibrary.ComplexDynamics.Tuning.RootAccess

/-! Specialization of unmarked fixed points throughout the wake. -/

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

/-- A non-unit fixed point at the root repels, also for a satellite
root whose exact dynamical period is smaller than the ray period. -/
theorem root_fixed_repels (hw : WakeData α β m w)
    (hf : (quadraticMap w)^[m+1] z = z) (hn : value (m+1) (w,z) ≠ 1) :
    1 < ‖value (m+1) (w,z)‖ := by
  obtain ⟨_,hJ⟩ := seed_exists hw
  rcases lt_trichotomy ‖value (m+1) (w,z)‖ 1 with h|h|h
  · have ha := attracts_minimal (Nat.succ_pos m) hf h
    exact (hJ.front.2 (locus_interior _ ⟨_,ha⟩)).elim
  · obtain ⟨a,ha⟩ := unit_witness (root_portrait hw).1
    obtain ⟨j,_,he⟩ := same_neutral_orbit
      (show NeutralReturn (m+1) w z from ⟨Nat.succ_pos _,hf,h⟩)
      (show NeutralReturn (m+1) w a from ⟨ha.1,ha.2.1,by rw [ha.2.2,norm_one]⟩)
    exact (hn (he.symm ▸ (unit_at_shift ha j).2)).elim
  exact h

/-- Continuation of a periodic access to a repeller. In the perturbed
plane only the fixed point equation and proximity of the point are
required. No local connectivity of the perturbed Julia set is used. -/
theorem persistent_access (hh : RayModel w (seriesAt w)) (hn : 0 < n)
    (hf : (quadraticMap w)^[n] z = z) (hr : 1 < ‖value n (w,z)‖) :
    ∃ u k, 0 < k ∧ periodicDirection k u ∧ landsAt w u z ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (w,z), p.1 ∈ mandelbrotSet →
        (quadraticMap p.1)^[n] p.2 = p.2 → landsAt p.1 u p.2 := by
  have hj : z ∈ juliaBoundary w := by
    rw [boundary_julia]
    exact repelling_in_julia hn hf hr
  obtain ⟨u,hu⟩ := access_nonempty hh.trace hj
  obtain ⟨k,hk,hp⟩ := all_periodic_accesses hh.trace hh.parameter hh.regular hn hf hu
  have hv := repeat_direction (n := n) hp
  have hr' : 1 < ‖deriv ((quadraticMap w)^[n*k]) z‖ := by
    rw [iterate_mul,(((differentiable_quadraticMap w).iterate n z).hasDerivAt.iterate z hf k).deriv,
      norm_pow]
    exact one_lt_pow₀ hr hk.ne'
  obtain ⟨F,hF,_⟩ := LeanLibrary.AnalyticLanding.landing_branch hh.parameter hv.1
    (Nat.mul_pos hn hk) hv.2 hu.2 hr'
  refine ⟨u,k,hk,hp,hu.2,?_⟩
  filter_upwards [hF.unique, (continuous_fst.tendsto (w,z)).eventually
    (eventually_nhdsWithin_iff.mp hF.landing)] with p hu hl
  intro hc he
  have hi : (quadraticMap p.1)^[n*k] p.2 = p.2 := by
    rw [iterate_mul]
    exact (show IsFixedPt _ _ from he).iterate k
  rw [← hu hi]
  exact hl hc

/-- A limit of nonvertex fixed points in the small return must be
parabolic. The filled set of the small return may be disconnected. -/
theorem root_fixed_limit {ι : Type} {l : Filter ι} [l.NeBot] {C Z : ι → ℂ}
    (hw : WakeData α β m w) (hc : Tendsto C l (𝓝 w)) (hz : Tendsto Z l (𝓝 z))
    (h : ∀ᶠ i in l, ∃ x y U D V, Geometry (C i) α β m x y U D V ∧
      Z i ∈ trapped (C i) (m+1) U ∧ Z i ≠ x ∧
      (quadraticMap (C i))^[m+1] (Z i) = Z i) :
    UnitTime w z (m+1) := by
  have ht := hc.prodMk_nhds hz
  have hf : (quadraticMap w)^[m+1] z = z := by
    apply tendsto_nhds_unique _ hz
    refine (((joint_continuity (m+1)).1.continuousAt.tendsto.comp ht).congr' ?_)
    filter_upwards [h] with i hi
    obtain ⟨_,_,_,_,_,_,_,_,he⟩ := hi
    exact he
  refine ⟨Nat.succ_pos _,hf,?_⟩
  by_contra hn
  have hr := root_fixed_repels hw hf hn
  obtain ⟨u,k,hk,hu,hl,hp⟩ := persistent_access (parabolic_model (root_portrait hw).1)
    (Nat.succ_pos m) hf hr
  obtain ⟨i,⟨x,y,U,D,V,M,hi,hx,he⟩,hp'⟩ := (h.and (ht.eventually hp)).exists
  have hm := M.piece.gap.landing.parameter
  have ha := trapped_access M hm hi ⟨hu.1,hp' hm he⟩
    (fun j => ((show IsFixedPt _ _ from he).iterate j).eq.trans_ne hx)
  exact root_access_exclusion hw hk ⟨repeat_direction hu,ha⟩ hl hf hr

end LeanLibrary.Tuning
