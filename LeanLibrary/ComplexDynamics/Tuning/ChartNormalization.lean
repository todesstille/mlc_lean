module

public import LeanLibrary.ComplexDynamics.Tuning.RootDirections

/-! Normalization of the exterior chart as an inverted Riemann map. -/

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

theorem full_filled (hc : c ∈ mandelbrotSet) : FullContinuum (filled c) := by
  have h := chosen_chart hc
  refine ⟨filled_compact _,connected_filled h,?_,critical_filled hc,?_⟩
  · rw [show (filled c)ᶜ = outside c from Set.ext fun _ => outside_iff.symm]
    exact FiniteBoundary.connected_exterior h
  by_cases hn : c = 0
  · subst c
    exact ⟨1,cycle_filled one_pos (show IsPeriodicPt (quadraticMap 0) 1 1 by
      change (1:ℂ)^2 + 0 = 1; norm_num),one_ne_zero⟩
  · exact ⟨c,by simpa [quadraticMap] using (filled_iter_iff c 0 1).mpr (critical_filled hc),hn⟩

private def invertedCoord (g : ℂ → ℂ) (z : ℂ) :=
  if z = 0 then 0 else diskCoord g z⁻¹

/-- Identify the inverted Böttcher chart with the normalized Riemann map
used for access through connected sets. -/
theorem exterior_normalization (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g) :
    ∃ F, OuterMap (filled c) F ∧ EqOn (outerPoint (filled c) F) (externalPoint g) puncturedBall := by
  let F := invertedCoord g
  let K := filled c
  have h₀ : (0:ℂ) ∈ unitBall := mem_ball_self one_pos
  have hf : F 0 = 0 := by simp [F,invertedCoord]
  have hi : inverseValue g 0 = 0 := by simp [inverseValue]
  have h₁ : MapsTo (inverseValue g) unitBall (invDomain K) := by
    intro z hz
    by_cases hn : z = 0
    · exact Or.inl (hn ▸ hi)
    exact Or.inr (by rw [← reciprocal_external,inv_inv]
                     exact outside_iff.mp (h.bijective.mapsTo ⟨hz,hn⟩))
  have h₂ : MapsTo F (invDomain K) unitBall := by
    intro z hz
    rcases hz with rfl|hz
    · rwa [hf]
    have hn : z ≠ 0 := fun he => hz (by rw [he,inv_zero]; exact critical_filled hc)
    simp only [F,invertedCoord,ite_eq_right hn]
    exact (coord_maps h (outside_iff.mpr hz)).1
  have hl : LeftInvOn F (inverseValue g) unitBall := by
    intro z hz
    by_cases hn : z = 0
    · rwa [hn,hi]
    have hz' : z ∈ puncturedBall := ⟨hz,hn⟩
    have hn' := outside_ne_zero hc (h.bijective.mapsTo hz')
    simp only [F,invertedCoord,← reciprocal_external,inv_ne_zero hn',ite_false,inv_inv]
    exact (inverse_on h).1 hz'
  have hr : LeftInvOn (inverseValue g) F (invDomain K) := by
    intro z hz
    rcases hz with rfl|hz
    · rwa [hf]
    have hn : z ≠ 0 := fun he => hz (by rw [he,inv_zero]; exact critical_filled hc)
    simp only [F,invertedCoord,ite_eq_right hn,← reciprocal_external,
      (inverse_on h).2 (outside_iff.mpr hz),inv_inv]
  have hb : BijOn F (invDomain K) unitBall := (show InvOn (inverseValue g) F _ _ from
    ⟨hr,hl⟩).bijOn h₂ h₁
  obtain ⟨ha,hd⟩ := inverse_regular (h.analytic _ h₀) h.normalized
  have ha' := (inverse_regular_at isOpen_ball h₀ ha (hd.trans_ne one_ne_zero) hl).1
  have he : F ∘ inverseValue g =ᶠ[𝓝 0] id := (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ unitBall from ball_mem_nhds _ one_pos).mono fun _ hz => hl hz
  have he' := he.deriv_eq (𝕜 := ℂ)
  rw [deriv_comp _ ha'.differentiableAt ha.differentiableAt,hd,mul_one,hi,deriv_id] at he'
  rw [hi] at ha'
  refine ⟨F,⟨full_filled hc,Or.inl rfl,?_,hb,hf,he'.symm ▸ zero_lt_one⟩,?_⟩
  · intro z hz
    by_cases hn : z = 0
    · subst z; exact ha'.differentiableAt.differentiableWithinAt
    have hz' : z⁻¹ ∈ outside c := outside_iff.mpr (hz.resolve_left hn)
    have hh := (coord_regular h hz').1.differentiableAt.comp z
      (differentiableAt_inv (𝕜 := ℂ) hn)
    exact (hh.congr_of_eventuallyEq ((eventually_ne_nhds hn).mono
      (fun a ha => show F a = _ by simp [F,invertedCoord,ha]))).differentiableWithinAt
  · intro z hz
    have ht := hb.invOn_invFunOn.1 (h₁ hz.1)
    rw [hl hz.1] at ht
    rw [outerPoint,innerParam,ht,← reciprocal_external,inv_inv]

end LeanLibrary.Tuning
