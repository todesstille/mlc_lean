module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem image_closed_disk {p : ℕ} {b : ℂ} {F : ℂ → ℂ}
    (hg : Uniformizes p (region p b) F) (ha : AnalyticOnNhd ℂ F closedDisk) :
    F '' closedDisk = closure (region p b) := by
  -- BEGIN PROOF
  have himage : F '' disk = region p b := by
    apply Subset.antisymm hg.backward.image_subset
    intro x hx
    exact ⟨mu p x, hg.forward hx, hg.left hx⟩
  have hD : closure disk = closedDisk := closure_ball (0 : ℂ) one_ne_zero
  have hcont : ContinuousOn F (closure disk) := hD.symm ▸ ha.continuousOn
  have hcompact : IsCompact (F '' closedDisk) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn ha.continuousOn
  apply Subset.antisymm
  · rw [← hD, ← himage]
    exact hcont.image_closure
  · apply closure_minimal _ hcompact.isClosed
    rw [← himage, ← hD]
    exact image_mono subset_closure
  -- END PROOF

end LeanLibrary.BoundaryExtension
