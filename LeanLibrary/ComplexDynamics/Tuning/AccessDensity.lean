module

public import LeanLibrary.ComplexDynamics.Tuning.MarkedOrder

/-! No angular cylinder is collapsed. Probes with controlled dyadic images exist on every scale. -/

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
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem ordered_sum {a b d : ℝ} (hab : a < b) (hbd : b < d) (hd : d < a+1) :
    cyclicSum (direction a) (direction b) (direction d) = -Real.pi := by
  rw [cyclicSum,ordered_gap hab (by linarith),ordered_gap hbd (by linarith),
    gap_reverse (direction d),ordered_gap (hab.trans hbd) hd]
  ring

theorem reversed_sum (u v w : ℂ) : cyclicSum u w v = -cyclicSum u v w := by
  rw [cyclicSum,cyclicSum,gap_reverse u w,gap_reverse w v,gap_reverse v u]
  ring

theorem cycle_sum (u v w : ℂ) : cyclicSum u v w = cyclicSum v w u := by
  unfold cyclicSum
  ring

theorem endpoint_cantor (hw : WakeData α β m w)
    (hu : u ∈ ({direction α,direction β} : Set ℂ)) : u ∈ angularCantor α β m :=
  (edges_return (N := 1) hw hu).2

namespace AccessMap

theorem probes (h : AccessMap α β m c d H A) (hw : WakeData α β m w) (z : ℂ) :
    ∃ a ∈ angularCantor α β m, A a ≠ 1 ∧ A a ≠ z := by
  have he : direction α ∈ ({direction α,direction β} : Set ℂ) := by simp
  obtain ⟨a,ha,_,ha'⟩ := h.one_step_lift hw (endpoint_cantor hw he)
    (v := -1) (by rw [h.endpoint hw he]; norm_num)
  by_cases hz : (-1:ℂ) = z
  · obtain ⟨b,hb,_,hb'⟩ := h.one_step_lift hw ha (v := I) (by rw [ha',I_sq])
    refine ⟨b,hb,?_,?_⟩
    · rw [hb']; intro hh; simpa using congrArg Complex.im hh
    · rw [hb',← hz]; intro hh; simpa using congrArg Complex.im hh
  exact ⟨a,ha,by rw [ha']; norm_num,ha'.trans_ne hz⟩

theorem near (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    {s : ℝ} (hs : s ∈ Icc α β) (hu : direction s ∈ angularCantor α β m)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo α β, direction t ∈ angularCantor α β m ∧ dist s t < ε ∧
      A (direction t) ≠ 1 ∧ A (direction t) ≠ z := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((β-α)/ε) (lt_trans (by norm_num) (scale_gt_two hw))
  obtain ⟨a,ha,h1,h2⟩ := h.probes hw (squareIter k z)
  obtain ⟨b,hb,hb',he⟩ :=
    (unique_prepend hw ha (digits α β m k (direction s))).exists
  have hi := h.iterate hb k
  rw [hb'] at hi
  have hn : A b ≠ 1 := fun hh => h1 (by rw [hi,hh]; simp [squareIter])
  have hn' : A b ≠ z := fun hh => h2 (by rw [hi,hh])
  obtain ⟨t,ht,ht'⟩ := orbit_in_arc hw hb 0
  change b = direction t at ht'
  subst b
  have hd := same_cylinder hw hu hb hs ht rfl rfl he.symm
  have hlt : dist s t < ε :=
    hd.trans_lt ((div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀' hε).mp hk))
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,hb,hlt,hn,hn'⟩
  · rintro rfl; exact hn (h.endpoint hw (by simp))
  · rintro rfl; exact hn (h.endpoint hw (by simp))

end AccessMap

end LeanLibrary.Tuning
