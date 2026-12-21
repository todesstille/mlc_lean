module

public import LeanLibrary.ComplexDynamics.PeriodicEdges.Result

/-! Trapping the whole limb by two truncated rays and a cap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TruncatedWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
open LeanLibrary.DyadicOrientation LeanLibrary.ExteriorCone LeanLibrary.RayWindow
open LeanLibrary.UnitFractionOrbit LeanLibrary.LeftRay LeanLibrary.MeridianArc
open LeanLibrary.CriticalShot LeanLibrary.CompanionTip
open LeanLibrary.OuterBridge LeanLibrary.QuadraticShot
variable {n q : ℕ} {a s t δ x y B C : ℝ} {c : ℂ}

open LeanLibrary.PeriodicEdges
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.TwoWakeSides
open LeanLibrary.PairComplement LeanLibrary.WakeBoundary LeanLibrary.ClosedParameters
open LeanLibrary.GapParameters LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.MandelbrotConnected LeanLibrary.ParameterLevels
variable {b H : ℝ} {r : ℂ}

theorem in_window (h : WakeData a b n r) (hc : c ∈ openWake a b r)
    (he : c ∈ escapingParameters) : c ∈ parameterWindow a b := by
  obtain ⟨z,x,g,hg,hr⟩ := h.witness
  have hm := tip_member (direction_norm _) h.left
  have hi : c ∈ (wakeBoundary a b r)ᶜ := connectedComponentIn_subset _ _ hc
  refine (two_arcs he hi (phase_off_pair he hm)).resolve_right fun ho => ?_
  have hd := (wake_sides hg hr h.left h.right).2.1
  exact disjoint_left.mp hd hc
    (window_in_piece hg.upper (second_avoids hg.lower hg.upper hm) ho)

theorem side (h : WakeData a b n r) (hc : c ∈ frontier (openWake a b r))
    (ht : parameterHeight c ≤ H) :
    c = r ∨ ∃ y ∈ ({a,b} : Set ℝ), ∃ t ∈ Ioc (0:ℝ) H, parameterRay (direction y) t = c := by
  obtain ⟨z,x,g,hg,hr⟩ := h.witness
  rw [wake_identification hg hr h.left h.right,exact_wake_boundary hg hr h.left h.right] at hc
  rcases hc with (h₁|⟨t,hp,rfl⟩)|(h₂|⟨t,hp,rfl⟩)
  · exact Or.inl h₁
  · rw [parameter_ray_height (direction_norm _) hp] at ht
    exact Or.inr ⟨a,by simp,t,⟨hp,ht⟩,rfl⟩
  · exact Or.inl h₂
  rw [parameter_ray_height (direction_norm _) hp] at ht
  exact Or.inr ⟨b,by simp,t,⟨hp,ht⟩,rfl⟩

theorem top (h : WakeData a b n r) (hc : c ∈ openWake a b r)
    (hH : 0 < H) (ht : parameterHeight c = H) :
    ∃ y ∈ Ioo a b, parameterRay (direction y) H = c := by
  have he : c ∈ escapingParameters := fun hm =>
    hH.ne ((height_membership c).mpr hm |>.symm.trans ht)
  obtain ⟨_,⟨y,hy,rfl⟩,t,hp,rfl⟩ := in_window h hc he
  rw [parameter_ray_height (direction_norm _) hp] at ht
  exact ⟨y,hy,ht ▸ rfl⟩

end LeanLibrary.TruncatedWake
