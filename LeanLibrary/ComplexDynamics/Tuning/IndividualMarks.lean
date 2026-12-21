module

public import LeanLibrary.ComplexDynamics.Tuning.PathAccess

/-! Marked boundary values for individual accesses under straightening. -/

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

theorem transfer_repels {K : Set ℂ} {F : ℂ → ℂ}
    (hH : Surgery.Realizes F K d H) (hF : Differentiable ℂ F) (hi : MapsTo F K K)
    (hz : z ∈ K) (hf : F z = z) (hr : 1 < ‖deriv F z‖) :
    quadraticMap d (H z) = H z ∧ 1 < ‖deriv (quadraticMap d) (H z)‖ := by
  obtain ⟨_,_,hi',he⟩ := hH.topological.conjugates
  have hh := he _ (hi' hz)
  rw [hf] at hh
  refine ⟨hh.symm,lt_of_not_ge fun hn => ?_⟩
  have ha := (pull_multiplier hH hF hi hz one_pos
    (minimalPeriod_eq_one_iff_isFixedPt.mpr hh.symm) rfl hn).2
  rw [iterate_one] at ha
  exact hr.not_ge (ha.symm ▸ hn)

/-- The marked vertex and one opposing tip determine the two reference
directions in the target. -/
theorem individual_marks (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
    (hd : d ∈ mandelbrotSet)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H) :
    AccessImage c d H (DynamicalRays.direction α) 1 ∧
    AccessImage c d H (DynamicalRays.direction (leftInner α β m)) (-1) ∧
    landsAt d 1 (H x) ∧ landsAt d (-1) (H y) := by
  have ha := M.marked.gap.landing
  have hc := ha.parameter
  have hs := trapped_cycle M.piece
  obtain ⟨hfix,hr⟩ := transfer_repels hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp hs.onto.subset) hs.vertex hs.fixed M.repels
  have hn := (repelling_fixed hfix hr).2
  have hno (n : ℕ) : (quadraticMap d)^[n] (H x) ≠ 0 := by
    rwa [((show IsFixedPt _ _ from hfix).iterate n).eq]
  have htip (a : ℂ) (he : a ∈ ({DynamicalRays.direction α,DynamicalRays.direction β} : Set ℂ))
      (hl : RayEnd c (seriesAt c) a x) : AccessImage c d H a 1 ∧ landsAt d 1 (H x) := by
    have hu : a ∈ allAccess (seriesAt c) x := ⟨hl.unit,hl.landing⟩
    obtain ⟨v,hv,him⟩ := path_transfer hc hd hH.topological hs.vertex (fun n => hno _) hu
    have hh := him.step hc hd hH.topological hs.vertex hu
    rw [(endpoint_fixed hw he).eq] at hh
    have he' := him.unique hh
    rw [sq] at he'
    have hv' : v = 1 := mul_left_cancel₀ (norm_ne_zero_iff.mp (hv.1.trans_ne one_ne_zero))
      (he'.symm.trans (mul_one _).symm)
    subst v
    exact ⟨him,hv.2⟩
  obtain ⟨hl,hl'⟩ := htip _ (by simp) ha.left
  have hb := (htip _ (by simp) ha.right).1
  obtain ⟨_,_,_,_,_,hA⟩ := reference_access hw
  have hleft := M.marked.piece.left
  have hy := cantor_lands M hc (hA.half_anchor hw).1 hleft.landing
  obtain ⟨_,_,hi,he⟩ := hH.topological.conjugates
  have hy' := he y (hi hy)
  rw [M.marked.piece.preimage] at hy'
  have hn' (n : ℕ) : (quadraticMap d)^[n+1] (H y) ≠ 0 := by
    rw [iterate_succ_apply,← hy']
    exact hno _
  have hu : DynamicalRays.direction (leftInner α β m) ∈ allAccess (seriesAt c) y :=
    ⟨hleft.unit,hleft.landing⟩
  obtain ⟨v,hv,him⟩ := path_transfer hc hd hH.topological hy hn' hu
  have hh := him.step hc hd hH.topological hy hu
  rw [← angle_power,(inner_return M.marked.gap).1] at hh
  have hv' : v = -1 := (eq_or_eq_neg_of_sq_eq_sq v 1
    (by rw [hh.unique hb,one_pow])).resolve_left (by
      rintro rfl
      exact M.marked.piece.distinct (H.injective (landing_unique hv.2 hl')))
  subst v
  exact ⟨hl,him,hl',hv.2⟩

end LeanLibrary.Tuning
