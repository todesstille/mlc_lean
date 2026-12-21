module

public import LeanLibrary.ComplexDynamics.Tuning.AccessLimit

/-! The whole two-window Cantor set gives accesses to the little filled set whenever rays land. -/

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
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem window_ray_closure (M : Geometry c α β m x y U D V)
    (hu : u ∈ closedWindows α β m) {t : ℝ} (ht : 0 < t) :
    dynRay (seriesAt c) u t ∈ closure U := by
  have he (a : ℝ) (ha : a ∈ fourEdges α β m) :
      dynRay (seriesAt c) (direction a) t ∈ closure U :=
    edge_in_closure M.piece.gap M.piece.piece ha ⟨_,ht,rfl⟩
  rw [closedWindows,left_digit,right_digit] at hu
  rcases hu with ⟨a,⟨ha,hb⟩,rfl⟩|⟨a,⟨ha,hb⟩,rfl⟩
  · rcases ha.eq_or_lt with rfl|ha
    · exact he _ (by simp [fourEdges])
    rcases hb.eq_or_lt with rfl|hb
    · exact he _ (by simp [fourEdges])
    exact subset_closure ((ray_windows M.marked (direction_norm _) ht).mpr
      (Or.inl ⟨a,⟨ha,hb⟩,rfl⟩))
  · rcases ha.eq_or_lt with rfl|ha
    · exact he _ (by simp [fourEdges])
    rcases hb.eq_or_lt with rfl|hb
    · exact he _ (by simp [fourEdges])
    exact subset_closure ((ray_windows M.marked (direction_norm _) ht).mpr
      (Or.inr ⟨a,⟨ha,hb⟩,rfl⟩))

theorem cantor_unit (hu : u ∈ angularCantor α β m) : ‖u‖ = 1 := by
  have hh := hu 0
  simp only [Nat.mul_zero,squareIter,pow_zero,pow_one] at hh
  rcases hh with ⟨a,_,rfl⟩|⟨a,_,rfl⟩ <;> exact direction_norm a

theorem cantor_lands (M : Geometry c α β m x y U D V) (hc : c ∈ mandelbrotSet)
    (hu : u ∈ angularCantor α β m) (hz : Lands (seriesAt c) u z) :
    z ∈ trapped c (m+1) U := by
  have he : RayEnd c (seriesAt c) u z := ⟨chosen_chart hc,cantor_unit hu,hz⟩
  refine ⟨end_inside he,fun i => ?_⟩
  rw [← iterate_mul]
  apply isClosed_closure.mem_of_tendsto (ray_after he hc ((m+1)*i)).landing
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact window_ray_closure M (hu i) ht

/-- The converse holds without local connectivity away from the backward
orbit of the marked vertex. Extra accesses there need not be marked. -/
theorem trapped_access (M : Geometry c α β m x y U D V) (hc : c ∈ mandelbrotSet)
    (hz : z ∈ trapped c (m+1) U) (hu : u ∈ allAccess (seriesAt c) z)
    (hne : ∀ i : ℕ, ((quadraticMap c)^[m+1])^[i] z ≠ x) :
    u ∈ angularCantor α β m := by
  intro i
  have hs := trapped_cycle M.piece
  have hinv : MapsTo _ _ _ := image_subset_iff.mp hs.onto.subset
  have hi := hinv.iterate i hz
  have he := ray_after (show RayEnd c (seriesAt c) u z from
    ⟨chosen_chart hc,hu.1,hu.2⟩) hc ((m+1)*i)
  rw [iterate_mul] at he
  have hf : ((quadraticMap c)^[m+1])^[i] z ∉ frontier U := by
    intro hh
    have hh' := (show _ ∈ frontier U ∩ filled c from ⟨hh,hi.1⟩)
    rw [filled_tips M.piece.gap M.piece.result] at hh'
    rcases hh' with hh'|hh'
    · exact hne i hh'
    exact hne (i+1) (by rw [iterate_succ_apply',show _ = y from hh',M.piece.result.preimage])
  exact open_subset_windows ((landing_windows M.marked ⟨he.unit,he.landing⟩ hf).mp
    ((nonfrontier_closure M.piece.result.degree.source hf).mp (trapped_inside hi)))

end LeanLibrary.Tuning
