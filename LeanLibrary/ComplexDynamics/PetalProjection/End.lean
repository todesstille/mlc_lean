module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem shift_endpoint {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {a y : ℂ} (hy : y ∈ P.region) {m : ℕ}
    (he : P.coord y = P.coord a + m) (hm : f^[m] a = P.inv (P.coord a + m))
    (hs : Segment f P.region a m) : Shift P a y m := by
  -- BEGIN PROOF
  rw [← he] at hm
  exact ⟨he, hm.trans (P.left hy), hs⟩
  -- END PROOF

end LeanLibrary.PetalProjection
