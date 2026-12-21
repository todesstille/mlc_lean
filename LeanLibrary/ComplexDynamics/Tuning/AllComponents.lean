module

public import LeanLibrary.ComplexDynamics.Tuning.ParabolicRigidity
public import LeanLibrary.ComplexDynamics.Tuning.TreeExtension

/-! Milnor §8. Unique lifting on the closures of all hyperbolic components. -/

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

theorem Seed.component_injective (h : Seed α β m w J) (hD : IsComponent n D)
    (hd : d ∈ closure D) : (fiber α β m w d).Subsingleton := by
  obtain ⟨r,hr,_⟩ := unique_root hD
  have he := h.same_count hD hd hr.2.1.1
  have hl : (fiber α β m w r).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (h.parabolic_finite hr.2.2)).mpr
      (fun {_ _} ha hb => parabolic_unique h.wake hr.2.2 ha hb)
  exact fun _ ha _ hb => (Set.ncard_le_one_iff (h.finite_fiber hD hd)).mp (he.trans_le hl) ha hb

/-- All periods, arbitrary primitive or satellite seed. The proof of
existence uses the exact center budget, without assuming that hyperbolic
parameters are dense. -/
theorem component_unique (hw : WakeData α β m w) (hD : IsComponent n D)
    (hd : d ∈ closure D) : ∃! c, StraightensTo α β m w c d := by
  obtain ⟨J,h⟩ := seed_exists hw
  refine h.injection_criterion.mpr ?_ n D hD d hd
  rintro k a ⟨_,K,hK,ha,_⟩
  exact h.component_injective hK (subset_closure ha)

theorem parabolic_tuning (hw : WakeData α β m w) (hd : Parabolic n d) :
    ∃! c, StraightensTo α β m w c d := by
  obtain ⟨_,hr,_⟩ := unique_root_component hd
  exact component_unique hw hr.1 hr.2.1.1

theorem component_lift (hw : WakeData α β m w) (hD : IsComponent n D) :
    ∃! K, ExactLift α β m w n K D := by
  obtain ⟨J,h⟩ := seed_exists hw
  obtain ⟨d,hd,_⟩ := unique_root hD
  exact h.lift_from_one hD hd.2.1.1 (parabolic_tuning hw hd.2.2)

theorem component_tuning (hw : WakeData α β m w) (hD : IsComponent n D) :
    ∃ K, ExactLift α β m w n K D ∧
      ∃ T : closure D ≃ₜ closure K,
        ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  obtain ⟨J,h⟩ := seed_exists hw
  obtain ⟨K,hK,_⟩ := component_lift hw hD
  obtain ⟨d,hd,_⟩ := unique_root hD
  obtain ⟨c,hc,_⟩ := parabolic_tuning hw hd.2.2
  have hi : closure K ⊆ returnLocus α β m w := by
    intro a ha
    obtain ⟨_,_,he⟩ := hK.preimage.symm.subset ha
    exact he.source hw
  obtain ⟨T,ht⟩ := h.component_section hK.source hi hD
    (hK.preimage.subset ⟨d,hd.2.1.1,hc⟩) hd.2.1.1 hc
  exact ⟨K,hK,T,fun z a => ⟨fun he => he ▸ ht z,fun he =>
    (hK.unique z.property).unique (ht z) he⟩⟩

end LeanLibrary.Tuning
