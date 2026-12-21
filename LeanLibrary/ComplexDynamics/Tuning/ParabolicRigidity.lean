module

public import LeanLibrary.ComplexDynamics.Tuning.NeutralTransfer

/-! Injectivity over every parabolic parameter by transport of the source characteristic pair. -/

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
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem access_match {G : ℂ ≃ₜ ℂ} {B : ℂ → ℂ} {a : ℂ}
    (hw : WakeData α β m w) (hn : 0 < n)
    (h : AccessMap α β m c d H A)
    (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (h' : AccessMap α β m a d G B)
    (hg : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) V) d G)
    (hu : u ∈ returnAngles α β m n) (hl : Lands (seriesAt c) u z) :
    Lands (seriesAt a) u (G.symm (H z)) := by
  have he := (h.tip hu.2 hl).2
  rw [h.periodic_identification hw hh h' hg hn hu] at he
  have heq := landing_unique (h'.landing _ hu.2).2 he
  rw [← heq,G.symm_apply_apply]
  exact h'.source.trace.landing _ (cantor_unit hu.2)

/-- Use the characteristic pair of the first **source**. Its two dynamic
rays carry the same target directions for the second source. Joint
landing transfers back, and the remaining gap tests involve only angles. -/
theorem parabolic_unique {a : ℂ} (hw : WakeData α β m w)
    (hd : Parabolic n d) (hc : StraightensTo α β m w c d)
    (ha : StraightensTo α β m w a d) : c = a := by
  by_cases hn : d = 1/4
  · exact (hc.cusp.mp hn).trans (ha.cusp.mp hn).symm
  obtain ⟨_,U,_,_,H,A,M,hh,h⟩ :=
    StraightensTo.parabolic_access_map hw hc (mt hc.cusp.mpr hn) hd
  obtain ⟨_,V,_,_,G,B,M',hg,h'⟩ :=
    StraightensTo.parabolic_access_map hw ha (mt ha.cusp.mpr hn) hd
  obtain ⟨J,hJ⟩ := seed_exists hw
  obtain ⟨_,hc',_⟩ := hJ.parabolic_lift hd hc
  obtain ⟨_,ha',_⟩ := hJ.parabolic_lift hd ha
  have hp := parabolic_positive hd
  have ht := (wake_long hw).trans_le (Nat.le_mul_of_pos_right (m+1) hp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (m+1)*n ≠ 0 by omega)
  have hc0 := hc'.2.2
  have ha0 := ha'.2.2
  rw [hk] at hc0 ha0 ht
  obtain ⟨x,b,e,hx,_,hgap,hbe,_⟩ := characteristic_pair hc0 ht
  have ht' : UnitTime c x ((m+1)*n) := hk.symm ▸ hx.time
  have hr {u : ℂ} (hl : Lands (seriesAt c) u x) (hu : ‖u‖ = 1)
      (hp' : ParameterLands u c) : u ∈ returnAngles α β m n :=
    (return_angle_iff hw hp ((parabolic_all_angles hc'.2.2 ht').2.2.2 u ⟨hu,hl⟩).1 hp').mpr
      (hc.source hw)
  have hl := hgap.landing.left.landing
  have hr' := hgap.landing.right.landing
  have hlb := hr hl (direction_norm _) hbe.left
  have hre := hr hr' (direction_norm _) hbe.right
  have hl' := access_match hw hp h hh h' hg hlb hl
  have hr'' := access_match hw hp h hh h' hg hre hr'
  have hu := (neutral_transfer hh (cantor_lands M h.source.parameter hlb.2 hl) hp).mp ht'
  have hu' := neutral_transfer hg (cantor_lands M' h'.source.parameter hlb.2 hl') hp
  rw [G.apply_symm_apply] at hu'
  exact characteristic_rigidity hbe hgap ha0 (by rw [← Nat.succ_eq_add_one,← hk]; exact hu'.mpr hu) hl' hr''

end LeanLibrary.Tuning
