module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Defs

public section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

theorem match_branch {R : ℝ} {A : Set ℂ} {c w : ℂ} {P f H : ℂ → ℂ}
    (h : WholeRegion c A) (hn : c ∉ A) (hp : ContinuousOn P (halfDomain R))
    (hi : MapsTo P (halfDomain R) (halfDomain R)) (hf : ContinuousOn f (halfDomain R))
    (ha : MapsTo f (halfDomain R) A) (hh : ContinuousOn H (halfDomain R))
    (hw : w ∈ halfDomain R) (he : H (P w) = f w)
    (hq : ∀ z ∈ halfDomain R, quadraticMap c (H (P z)) = quadraticMap c (f z)) :
    ∀ z ∈ halfDomain R, H (P z) = f z := by
  -- BEGIN PROOF
  have hc : ContinuousOn (fun z => H (P z)) (halfDomain R) := hh.comp hp hi
  have hne (z : ℂ) (hz : z ∈ halfDomain R) : quadraticMap c (H (P z)) ≠ c := by
    rw [hq z hz]
    intro heq
    exact hn (heq ▸ h.forward (ha hz))
  have hEq := equal_roots (domain_data R).2.1.isPreconnected hw hc hf hq hne he
  exact fun z hz => hEq hz
  -- END PROOF

end LeanLibrary.HalfPlanePullback
