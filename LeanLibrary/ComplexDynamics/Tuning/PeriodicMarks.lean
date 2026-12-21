module

public import LeanLibrary.ComplexDynamics.Tuning.TowerHomeomorphism

/-! Exact transport of the two characteristic accesses at every deeper
satellite level. This does not require either Julia set to be locally connected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.TrappedReturn LeanLibrary.SatelliteNesting
open LeanLibrary.MarkedStraightening LeanLibrary.MilnorGeometry LeanLibrary.SatelliteTower
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedWake LeanLibrary.ReturnLocus
open LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParameterRays LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.FourRayReturn LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open CriticalRay

variable {α β : ℝ} {a b c d t x y z u v w : ℂ} {m n : ℕ}
  {U D V J : Set ℂ} {A : ℂ → ℂ} {G H : ℂ ≃ₜ ℂ}
open LeanLibrary.RayPersistence LeanLibrary.FullPrimaryPortrait LeanLibrary.PhaseCoincidence

/-- The angular model from any reference pair transports each access to
a periodic point. The target parameter may itself be a center. -/
theorem periodic_access_image (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
    (he : StraightensTo α β m w c d)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hA : AccessMap α β m a b G A)
    (hG : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) J) b G)
    (hu : u ∈ angularCantor α β m) (hl : landsAt c u z)
    (hn : 0 < n) (hp : IsPeriodicPt (quadraticMap c) n z) :
    AccessImage c d H u (A u) ∧ landsAt d (A u) (H z) := by
  have hc := M.marked.gap.landing.parameter
  have hd := he.target hw
  by_cases h : NoReturn d
  · have hz := cantor_lands M hc hu hl
    have hi := image_subset_iff.mp (trapped_cycle M.piece).onto.subset
    obtain ⟨_,_,hi',he'⟩ := conjugate_power hH.topological
      ((differentiable_quadraticMap c).iterate _).continuous hi n
    have ht : IsPeriodicPt (quadraticMap d) n (H z) :=
      (he' z (hi' hz)).symm.trans (congrArg H (hp.iterate (m+1)).eq)
    have hne (i : ℕ) : (quadraticMap d)^[i+1] (H z) ≠ 0 := by
      intro hzero
      have h0 := ht.apply_iterate (i+1)
      rw [hzero] at h0
      exact h n hn (by simpa only [quadraticMap_zero_right] using h0.apply.eq)
    obtain ⟨v,hv,him⟩ := path_transfer hc hd hH.topological hz hne ⟨cantor_unit hu,hl⟩
    rw [individual_angle hw M hd hH hA hG hu hl hv him]
    exact ⟨him,hv.2⟩
  unfold NoReturn at h
  push Not at h
  obtain ⟨k,hk,hk'⟩ := h
  obtain ⟨l,_,_,⟨r,_,rfl⟩,hr⟩ := return_center_component hk (center_of_return hk')
  have ht := connectedComponentIn_subset (locus l) r hr
  have h' := hA.common hw hG M hH (hyperbolic_model (he.hyperbolic_source ht))
    (hyperbolic_model ht)
  exact ⟨h'.limit _ hu,(h'.tip hu hl).2⟩

end LeanLibrary.Tuning
