module

public import LeanLibrary.ComplexDynamics.TruncatedWake.Boundary

/-! TruncatedWake — Maximum. -/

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

/-- Control on the two rays up to height H and the intervening arc at H
controls the full closed limb. The centre is arbitrary. -/
theorem trap (h : WakeData a b n r) (hH : 0 < H) (p : ℂ)
    (hr : dist r p ≤ B)
    (he : ∀ y ∈ ({a,b} : Set ℝ), ∀ t ∈ Ioc (0:ℝ) H, dist (parameterRay (direction y) t) p ≤ B)
    (hf : ∀ y ∈ Ioo a b, dist (parameterRay (direction y) H) p ≤ B)
    (hc : c ∈ closedWake a b r) : dist c p ≤ B := by
  have hm := compact_body hH.le
  have ss : openWake a b r ∩ greenBody H ⊆ greenBody H := inter_subset_right
  have hs : ∀ z ∈ frontier (openWake a b r), parameterHeight z ≤ H → dist z p ≤ B := by
    intro z hz ht
    rcases side h hz ht with rfl|⟨y,hy,t,hp,rfl⟩
    · exact hr
    exact he y hy t hp
  rw [wake_formula h] at hc
  rcases hc with h₁|⟨hm₁,hw⟩
  · exact h₁.symm ▸ hr
  rw [dist_eq_norm]
  refine norm_le_of_forall_mem_frontier_norm_le (f := fun z : ℂ => z - p)
    (hm.isBounded.subset ss) (differentiable_id.sub_const p).diffContOnCl ?_
      (subset_closure ⟨hw, ((height_membership c).mpr hm₁).le.trans hH.le⟩)
  intro z hz
  rw [← dist_eq_norm]
  rcases frontier_inter_subset _ _ hz with ⟨hz,hg⟩|⟨hz,hg⟩
  · rw [hm.isClosed.closure_eq] at hg
    exact hs z hz hg
  have ht : parameterHeight z = H :=
    frontier_le_subset_eq continuous_parameter_height continuous_const hg
  by_cases hw' : z ∈ openWake a b r
  · obtain ⟨y,hy,rfl⟩ := top h hw' hH ht
    exact hf y hy
  exact hs z ⟨hz,fun hi => hw' (interior_subset hi)⟩ ht.le

end LeanLibrary.TruncatedWake
