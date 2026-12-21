module

public import LeanLibrary.ComplexDynamics.Tuning.IndividualDigits

/-! Uniform approach to the unit circle for the straightened multiplier at a wake root. -/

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
open LeanLibrary.FixedPairUniqueness

/-- For a multiplier separated from the unit circle, there is a uniform
common period for *all* accesses to the fixed point. -/
theorem uniform_fixed_access (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ {d x : ℂ}, d ∈ mandelbrotSet → quadraticMap d x = x →
      ε < Real.log ‖deriv (quadraticMap d) x‖ →
      ∀ v ∈ allAccess (seriesAt d) x, squareIter q v = v := by
  obtain ⟨q,hq,hb⟩ := uniform_repelling_ray one_pos hε
  refine ⟨q,hq,?_⟩
  intro d x hd hf hr
  have hh : 1 < ‖deriv (quadraticMap d) x‖ :=
    lt_of_not_ge fun h => (hε.trans hr).not_ge (Real.log_nonpos (norm_nonneg _) h)
  obtain ⟨u,hu,he,hl⟩ := hb (chosen_chart hd) (x := x)
    (by rwa [iterate_one]) (by rwa [iterate_one])
  rw [one_mul] at he
  rw [one_access_cycle hd (chosen_chart hd) hf (repelling_fixed hf hh).2 hq
    (show periodicDirection q u from ⟨hu,he⟩) hl]
  rintro _ ⟨k,_,rfl⟩
  rw [← square_comp,Nat.add_comm,square_comp,he]

/-- Pull a common period of the target accesses back through the
straightening. This uses just one landing ray on the source. -/
theorem lift_access_period (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
    (hd : d ∈ mandelbrotSet)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hz : z ∈ trapped c (m+1) U) (hne : z ≠ x) (hf : (quadraticMap c)^[m+1] z = z)
    (hr : 1 < ‖value (m+1) (c,z)‖)
    (hq : ∀ v ∈ allAccess (seriesAt d) (H z), squareIter q v = v) :
    ∃ u, periodicDirection ((m+1)*q) u ∧ landsAt c u z := by
  have hs : OtherFixed α β m c z := ⟨_,_,_,_,_,M,hz,hne,hf⟩
  obtain ⟨_,_,u,hu,hl⟩ := hs.periodic_access hr
  have hacc : u ∈ allAccess (seriesAt c) z := ⟨hu.1,hl⟩
  obtain ⟨hg,hr'⟩ := transfer_repels hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp (trapped_cycle M.piece).onto.subset) hz hf hr
  have hn (n : ℕ) : (quadraticMap d)^[n+1] (H z) ≠ 0 := by
    rw [((show IsFixedPt _ _ from hg).iterate _).eq]
    exact (repelling_fixed hg hr').2
  obtain ⟨v,hv,hi⟩ := path_transfer hs.parameter hd hH.topological hz hn hacc
  exact ⟨u,⟨hu.1,(Individual.period_iff hw M hd hH hz hne hf hacc hv hi q).mpr
    (hq v hv)⟩,hl⟩

/-- Uniform radial convergence on the repelling side. No bound on
the quasiconformal distortion is assumed, even at the fixed point. -/
theorem root_target_log (hw : WakeData α β m w) (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 w, ∀ {d x y : ℂ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ},
      Geometry c α β m x y U D V → d ∈ mandelbrotSet →
      Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H →
      ∀ z ∈ trapped c (m+1) U, z ≠ x → (quadraticMap c)^[m+1] z = z →
      1 < ‖value (m+1) (c,z)‖ →
      0 < Real.log ‖deriv (quadraticMap d) (H z)‖ ∧
        Real.log ‖deriv (quadraticMap d) (H z)‖ < ε := by
  obtain ⟨q,hq,hb⟩ := uniform_fixed_access (half_pos hε)
  filter_upwards [root_excludes_period hw (Nat.mul_pos (Nat.succ_pos m) hq)] with c hc
  intro d x y U D V H M hd hH z hz hn hf hr
  obtain ⟨hg,hr'⟩ := transfer_repels hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp (trapped_cycle M.piece).onto.subset) hz hf hr
  refine ⟨Real.log_pos hr',lt_of_not_ge fun he => ?_⟩
  obtain ⟨u,hu,hl⟩ := lift_access_period hw M hd hH hz hn hf hr
    (hb hd hg ((half_lt_self hε).trans_le he))
  exact hc z ⟨_,_,_,_,_,M,hz,hn,hf⟩ u hu hl

end LeanLibrary.Tuning
