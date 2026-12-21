module

public import LeanLibrary.ComplexDynamics.Tuning.AnchorAccess

/-! Binary digits recovered from target directions uniformly in the source parameter. -/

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

/-- The orientation convention is that of the reciprocal Böttcher
coordinate. This test is used away from the real diameter. -/
def targetBit (v : ℂ) : Bool := by
  classical
  exact decide (cyclicSum 1 v (-1) = Real.pi)

def avoidsAnchor (v : ℂ) := ∀ j, squareIter j v ≠ 1

/-- The order test is local to the two marked angles and one given ray. -/
theorem read_of_order (hw : WakeData α β m w) (hh' : u ∈ openWindows α β m)
    (ho : cyclicSum 1 v (-1) = cyclicSum (direction α) u (direction (leftInner α β m))) :
    readDigit α β m u = targetBit v := by
  have ha := (root_portrait hw).2.choose_spec.upper
  have ⟨h1,h2,h3⟩ := digit_bounds hw
  classical
  unfold targetBit
  rw [ho]
  rcases hh' with ⟨a,⟨ha',ha''⟩,rfl⟩|⟨a,⟨ha',ha''⟩,rfl⟩
  · have hd : direction a ∈ digitArc α β m false := by
      rw [left_digit]; exact ⟨a,⟨ha'.le,ha''.le⟩,rfl⟩
    rw [read_digit hw hd,ordered_sum ha' ha'' (by linarith)]
    simp [show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
  · have hd : direction a ∈ digitArc α β m true := by
      rw [right_digit]; exact ⟨a,⟨ha'.le,ha''.le⟩,rfl⟩
    rw [read_digit hw hd,reversed_sum,ordered_sum h1 (h2.trans ha') (by linarith)]
    simp

namespace AccessMap

variable (h : AccessMap α β m c d H A)
  (hw : WakeData α β m w)
  (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)

include h hw hh in
theorem read (hu : u ∈ angularCantor α β m) (hne : (A u)^2 ≠ 1) :
    readDigit α β m u = targetBit (A u) := by
  have hn : A u ≠ 1 := fun e => hne (by rw [e,one_pow])
  have hn' : A u ≠ -1 := fun e => hne (by rw [e]; norm_num)
  have he : direction α ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hr := h.endpoint hw he
  obtain ⟨hl,hl'⟩ := h.half_anchor hw
  have ho := h.order hh (endpoint_cantor hw he) hu hl (hr.trans_ne hn.symm)
    (hn'.trans_eq hl'.symm) (by rw [hr,hl']; norm_num)
  rw [hr,hl'] at ho
  have hh' : u ∈ openWindows α β m := by
    by_contra hb
    have hu' : u ∈ closedWindows α β m := by simpa [squareIter] using hu 0
    exact hne ((h.step _ hu).symm.trans (h.endpoint hw (window_edge hw hu' hb)))
  exact read_of_order hw hh' ho

include h hw hh in
theorem read_word (hu : u ∈ angularCantor α β m) (hn : avoidsAnchor (A u)) (k : ℕ) :
    digits α β m k u = fun j : Fin k => targetBit (squareIter j.val (A u)) := by
  funext j
  unfold digits
  rw [iter_squareIter,h.read hw hh (cantor_forward hu _),h.iterate hu]
  rw [h.iterate hu]
  exact fun e => hn (j.val+1) (by rw [square_comp]; simpa [squareIter] using e)

end AccessMap

theorem angular_unique (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (he : ∀ k, digits α β m k u = digits α β m k v) : u = v := by
  obtain ⟨s,hs,hs'⟩ := orbit_in_arc hw hu 0
  obtain ⟨t,ht,ht'⟩ := orbit_in_arc hw hv 0
  change u = direction s at hs'
  change v = direction t at ht'
  suffices s = t by rw [hs',ht',this]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((β-α) / dist s t)
    (lt_trans (by norm_num) (scale_gt_two hw))
  exact (same_cylinder hw hu hv hs ht hs' ht' (he k)).not_gt
    ((div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀' (dist_pos.mpr hn)).mp hk))

end LeanLibrary.Tuning
