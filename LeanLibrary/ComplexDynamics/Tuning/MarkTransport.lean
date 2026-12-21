module

public import LeanLibrary.ComplexDynamics.Tuning.PeriodicMarks

/-! Identify the two characteristic directions on the whole tuned copy
using the parabolic lift as a reference. -/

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
open LeanLibrary.MovingRayTurn LeanLibrary.ClosedRay
variable {γ δ η ξ : ℝ} {r e : ℂ} {l k : ℕ}

/-- The order on the two characteristic rays is fixed by the parabolic
parameter. It is the same for every realization over the larger copy. -/
theorem transport_characteristic
    (hw : WakeData α β m w) (hs : WakeData γ δ l r) (ht : WakeData η ξ k e)
    (hw' : β-α < 1/2) (hs' : δ-γ < 1/2) (hr : r ≠ w)
    (hroot : StraightensTo α β m w r e) (hp : l+1 = (m+1)*(k+1))
    (M : Geometry c α β m x y U D V) (he : StraightensTo α β m w c d)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hsrc : CharacteristicGap c (seriesAt c) z γ δ l)
    (htgt : CharacteristicGap d (seriesAt d) v η ξ k) :
    z ∈ trapped c (m+1) U ∧ H z = v ∧
      AccessImage c d H (direction γ) (direction η) ∧
      AccessImage c d H (direction δ) (direction ξ) := by
  have hc := (root_portrait ht).1
  have hl := hroot.source hw
  obtain ⟨_,J,_,_,G,A,M',hG,hA⟩ := hroot.parabolic_access_map hw hr hc
  obtain ⟨s,t,hw'',hs₁,ht₁⟩ := hA.projected_pair hw hG M' hs hw' hs' hr hl hp hc
  obtain ⟨hs₂,ht₂⟩ := ordered_pair_unique hw'' ht
  have hu := parabolic_cantor hw hl
    (show direction γ ∈ parameterAccess r by rw [root_access hs]; simp)
  have hv := parabolic_cantor hw hl
    (show direction δ ∈ parameterAccess r by rw [root_access hs]; simp)
  have hper : IsPeriodicPt (quadraticMap c) (l+1) z := by
    have hh := ray_after hsrc.landing.left hsrc.landing.parameter (l+1)
    rw [(endpoint_fixed hs (Or.inl rfl)).eq] at hh
    exact landing_unique hh.landing hsrc.landing.left.landing
  have hx := periodic_access_image hw M he hH hA hG hu hsrc.landing.left.landing
    (Nat.succ_pos _) hper
  have hy := periodic_access_image hw M he hH hA hG hv hsrc.landing.right.landing
    (Nat.succ_pos _) hper
  rw [hs₁.symm.trans hs₂] at hx
  rw [ht₁.symm.trans ht₂] at hy
  exact ⟨cantor_lands M hsrc.landing.parameter hu hsrc.landing.left.landing,
    landing_unique hx.2 htgt.landing.left.landing,hx.1,hy.1⟩

end LeanLibrary.Tuning
