module

public import LeanLibrary.ComplexDynamics.Tuning.AccessDensity

/-! The two marked directions are exactly the fiber of the fixed external access. -/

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

namespace AccessMap

variable (h : AccessMap α β m c d H A)
  (hw : WakeData α β m w)
  (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)

include h hw hh in
theorem interior_ne {s : ℝ} (hs : s ∈ Ioo α β)
    (hu : direction s ∈ angularCantor α β m) : A (direction s) ≠ 1 := by
  intro he
  have ha : direction α ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hb : direction β ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hl := endpoint_cantor hw ha
  have hr := endpoint_cantor hw hb
  obtain ⟨a,ha',ha'',hda,h1,_⟩ :=
    h.near hw (left_mem_Icc.mpr (hs.1.trans hs.2).le) hl 1 (sub_pos.mpr hs.1)
  obtain ⟨b,hb',hb'',hdb,h2,h3⟩ :=
    h.near hw (right_mem_Icc.mpr (hs.1.trans hs.2).le) hr (A (direction a)) (sub_pos.mpr hs.2)
  have he' := h.endpoint hw ha
  have h4 := h.order hh hl ha'' hb'' (he'.trans_ne h1.symm) h3.symm (h2.trans_eq he'.symm)
  have h5 := h.order hh hu ha'' hb'' (he.trans_ne h1.symm) h3.symm (h2.trans_eq he.symm)
  rw [Real.dist_eq,abs_lt] at hda hdb
  have has : a < s := by linarith
  have hsb : s < b := by linarith
  have hba : b < α+1 := hb'.2.trans (root_portrait hw).2.choose_spec.upper
  rw [he',ordered_sum ha'.1 (has.trans hsb) hba] at h4
  rw [he,h4,cycle_sum (direction s),reversed_sum,ordered_sum has hsb (by linarith [ha'.1])] at h5
  linarith [Real.pi_pos]

include h hw hh in
theorem anchor_iff (hu : u ∈ angularCantor α β m) :
    A u = 1 ↔ u ∈ ({direction α,direction β} : Set ℂ) := by
  refine ⟨fun he => ?_,h.endpoint hw⟩
  obtain ⟨s,hs,hs'⟩ := orbit_in_arc hw hu 0
  change u = direction s at hs'
  subst u
  rcases hs.1.eq_or_lt with rfl|hl
  · simp
  rcases hs.2.eq_or_lt with rfl|hr
  · simp
  exact (h.interior_ne hw hh ⟨hl,hr⟩ hu he).elim

include h hw in
theorem half_anchor :
    direction (leftInner α β m) ∈ angularCantor α β m ∧
    A (direction (leftInner α β m)) = -1 := by
  have hb : direction β ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hr := endpoint_cantor hw hb
  have he := (inner_return (root_portrait hw).2.choose_spec).1
  rw [angle_power] at he
  obtain ⟨hl,hm,hu⟩ := digit_bounds hw
  have hi : direction (leftInner α β m) ∈ angularCantor α β m := by
    intro i
    cases i with
    | zero =>
      simp only [Nat.mul_zero,squareIter,pow_zero,pow_one,closedWindows,left_digit]
      exact Or.inl ⟨_,right_mem_Icc.mpr hl.le,rfl⟩
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm,square_comp,he]
      exact hr i
  have hn : direction (leftInner α β m) ≠ direction β :=
    fun e => (hm.trans hu).ne (gap_injective (root_portrait hw).2.choose_spec.upper
      ⟨hl.le,(hm.trans hu).le⟩ ⟨(hl.trans (hm.trans hu)).le,le_rfl⟩ e)
  exact ⟨hi,(h.one_step_pair hw hi hr hn
    (he.trans (endpoint_fixed hw hb).eq.symm)).trans (congrArg Neg.neg (h.endpoint hw hb))⟩

end AccessMap

end LeanLibrary.Tuning
