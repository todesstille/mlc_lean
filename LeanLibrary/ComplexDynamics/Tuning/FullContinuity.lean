module

public import LeanLibrary.ComplexDynamics.Tuning.RayComparison

/-! Continuity of straightening on the full marked return locus, including its root. -/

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

/-- The nonvertex multiplier in any realization differs by a factor
exp e with e tending uniformly to zero. This includes both root types.
The assertion needs no uniform bound on the straightening charts. -/
theorem root_complex_transfer (hw : WakeData α β m w) (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 w, ∀ {d x y : ℂ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ},
      Geometry c α β m x y U D V → d ∈ mandelbrotSet →
      Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H →
      ∀ z ∈ trapped c (m+1) U, z ≠ x → (quadraticMap c)^[m+1] z = z →
      ∃ e : ℂ, ‖e‖ ≤ ε ∧
        deriv (quadraticMap d) (H z) = value (m+1) (c,z) * Complex.exp e := by
  obtain ⟨δ,hδ,ha⟩ := ray_comparison (Nat.succ_pos m) hε
  have ht : Tendsto (fun z : ℂ => Real.log ‖z‖) (𝓝 1) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℂ => z) (𝓝 1) (𝓝 1) from tendsto_id).norm.log (by simp)
  have hh : {z : ℂ | Real.log ‖z‖ < δ} ∈ 𝓝 1 := ht.eventually_lt_const hδ
  filter_upwards [root_target_log hw hδ,root_multiplier hw hh] with c htarget hsource
  intro d x y U D V H M hd hH z hz hn hf
  by_cases hr : 1 < ‖value (m+1) (c,z)‖
  · have hs : OtherFixed α β m c z := ⟨_,_,_,_,_,M,hz,hn,hf⟩
    obtain ⟨q,hq,u,hu,hl⟩ := hs.periodic_access hr
    obtain ⟨hg,hr'⟩ := transfer_repels hH ((differentiable_quadraticMap c).iterate _)
      (image_subset_iff.mp (trapped_cycle M.piece).onto.subset) hz hf hr
    have hn' (n : ℕ) : (quadraticMap d)^[n+1] (H z) ≠ 0 := by
      rw [((show IsFixedPt _ _ from hg).iterate _).eq]
      exact (repelling_fixed hg hr').2
    obtain ⟨v,hv,hi⟩ := path_transfer hs.parameter hd hH.topological hz hn' (u := u) ⟨hu.1,hl⟩
    obtain ⟨_,ho,hk,he⟩ := hH.topological.conjugates
    obtain ⟨e,he',hε'⟩ := ha (chosen_chart hs.parameter) (chosen_chart hd) hH.plane
      (image_outside hH.topological) (Eventually.mono (ho.mem_nhds (hk hz)) he)
      hf hg hr (hsource z hs) hr' (htarget M hd hH z hz hn hf hr).2 hq hu hl hv.1 hi
    exact ⟨e,hε',by rw [he',mul_div_cancel₀ _ (norm_pos_iff.mp (zero_lt_one.trans hr))]⟩
  rw [← M.thick.exactSet] at hH hz
  have hh' := (fixed_parameter M.restriction.1.1 hH hz hf rfl (le_of_not_gt hr)).1
  refine ⟨0,by simpa using hε.le,?_⟩
  rw [deriv_quadraticMap,hh',Complex.exp_zero,mul_one,mul_div_cancel₀ _ two_ne_zero]
  rfl

/-- Continuity of the forward straightening at the first root for
unrestricted approaches in the full marked return locus. -/
theorem root_straightening (hw : WakeData α β m w) {S : Set ℂ} (hS : S ∈ 𝓝 (1/4:ℂ)) :
    ∀ᶠ c in 𝓝 w, ∀ d, StraightensTo α β m w c d → d ∈ S := by
  let f (z : ℂ × ℂ) := cardioidParam (z.1 * Complex.exp z.2)
  have hc : Continuous f := by unfold f cardioidParam; fun_prop
  have ht := hc.tendsto (1,0)
  rw [show f (1,0) = 1/4 by simp [f,cardioidParam]; ring] at ht
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (ht hS)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hB
  filter_upwards [root_multiplier hw hA,root_complex_transfer hw (half_pos hε)] with c ha he
  intro d hd
  have hd' := hd.target hw
  rcases hd with ⟨_,rfl⟩|⟨_,_,y,U,D,V,M,H,hH⟩
  · exact mem_of_mem_nhds hS
  have hh := hH
  rw [← M.thick.exactSet] at hh
  obtain ⟨z,hz,hn,hf,hg⟩ := second_fixed M hh
  rw [M.thick.exactSet] at hz
  obtain ⟨e,he',heq⟩ := he M hd' hH z hz hn hf
  have h₁ := ha z ⟨_,_,_,_,_,M,hz,hn,hf⟩
  have h₂ := hsub (mem_ball_zero_iff.mpr (he'.trans_lt (half_lt_self hε)))
  have hh' : f (value (m+1) (c,z),e) ∈ S := hAB ⟨h₁,h₂⟩
  rw [fixed_multiplier_cardioid hg,heq]
  exact hh'

theorem continuous_at_root (hw : WakeData α β m w) (c : returnLocus α β m w)
    (hc : (c:ℂ) = w) : ContinuousAt (parameter hw) c := by
  have hh : (parameter hw c : ℂ) = 1/4 := (parameter_iff hw c).mpr (Or.inl ⟨hc,rfl⟩)
  apply tendsto_subtype_rng.mpr
  rw [hh]
  have ht : Tendsto (fun x : returnLocus α β m w => (x:ℂ)) (𝓝 c) (𝓝 w) :=
    by simpa only [hc] using (continuous_subtype_val.tendsto c)
  intro S hs
  exact (ht.eventually (root_straightening hw hs)).mono fun x hx => hx _ (parameter_spec hw x)

/-- Full forward continuity, including the root and arbitrary
nonhyperbolic parameters in the marked return locus. -/
theorem continuous_straightening (hw : WakeData α β m w) : Continuous (parameter hw) := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases h : (c:ℂ) = w
  · exact continuous_at_root hw c h
  · exact continuous_off_root hw c h

end LeanLibrary.Tuning
