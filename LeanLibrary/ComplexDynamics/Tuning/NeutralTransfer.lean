module

public import LeanLibrary.ComplexDynamics.Tuning.PeriodicTransfer

/-! Marked unit returns in either direction of a straightening, including nonleast times. -/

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

theorem neutral_transfer (h : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hz : z ∈ trapped c (m+1) U) (hn : 0 < n) :
    UnitTime c z ((m+1)*n) ↔ UnitTime d (H z) n := by
  let F := (quadraticMap c)^[m+1]
  have hi : MapsTo F (trapped c (m+1) U) (trapped c (m+1) U) :=
    fun _ hu => (trapped_shift.mp hu).2
  obtain ⟨B,hB,hk,he⟩ := conjugate_power h.topological
    ((differentiable_quadraticMap c).iterate _).continuous hi n
  have he' : ∀ᶠ a in 𝓝 z, H ((quadraticMap c)^[((m+1)*n)] a) = (quadraticMap d)^[n] (H a) := by
    rw [iterate_mul]
    exact (hB.eventually_mem (hk hz)).mono he
  have hf := (differentiable_quadraticMap c).iterate ((m+1)*n)
  have hg := (differentiable_quadraticMap d).iterate n
  constructor
  · rintro ⟨_,hp,hd⟩
    have hh := neutral_multiplier h.plane (Eventually.of_forall fun a => (hf a).continuousAt)
      (hf z).hasDerivAt hp ((congrArg norm hd).trans norm_one)
      (hg _).hasDerivAt he'
    exact ⟨hn,he'.self_of_nhds.symm.trans (congrArg H hp),hh.trans hd⟩
  · rintro ⟨_,hp,hd⟩
    have he'' : ∀ᶠ b in 𝓝 (H z), H.symm ((quadraticMap d)^[n] b) =
        (quadraticMap c)^[((m+1)*n)] (H.symm b) := by
      have hl := H.symm.continuous.tendsto (H z)
      rw [H.symm_apply_apply] at hl
      filter_upwards [hl.eventually he'] with b hb
      rw [H.apply_symm_apply] at hb
      rw [← hb,H.symm_apply_apply]
    have hh := neutral_multiplier (inverse_plane h.plane)
      (Eventually.of_forall fun a => (hg a).continuousAt)
      (hg _).hasDerivAt hp ((congrArg norm hd).trans norm_one)
      (hf _).hasDerivAt he''
    rw [H.symm_apply_apply] at hh
    exact ⟨Nat.mul_pos (Nat.succ_pos m) hn,H.injective (he'.self_of_nhds.trans hp),hh.trans hd⟩

/-- All the inequalities in the characteristic gap are angular. Once
the same two directions co-land at a unit return, they determine the
same parabolic parameter. -/
theorem characteristic_rigidity {a b : ℝ} (hc : WakeData a b k c)
    (hg : CharacteristicGap c (seriesAt c) x a b k)
    (hd : Parabolic (k+1) d) (hy : UnitTime d y (k+1))
    (hl : Lands (seriesAt d) (direction a) y) (hr : Lands (seriesAt d) (direction b) y) :
    c = d := by
  have hm := parabolic_in_set hd
  have ho := LeanLibrary.OrbitTurnSum.unit_regular hy
  have he : CharacteristicGap d (seriesAt d) y a b k :=
    { landing := ⟨hm,ho,ho 0,⟨chosen_chart hm,direction_norm _,hl⟩,
        ⟨chosen_chart hm,direction_norm _,hr⟩⟩
      lower := hg.lower
      upper := hg.upper
      leftReturn := hg.leftReturn
      rightReturn := hg.rightReturn
      first := hg.first
      gap := hg.gap
      minimal := hg.minimal }
  exact parameter_landing_unique hc.left (wake_at_parabolic hd hy he).left

end LeanLibrary.Tuning
