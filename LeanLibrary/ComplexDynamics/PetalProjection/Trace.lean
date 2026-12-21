module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem band_trace {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {a : ℂ} {m : ℕ}
    (hb : ∀ j ≤ m, P.coord a + j ∈ band P.width)
    (he : ∀ j ≤ m, f^[j] a = P.inv (P.coord a + j)) :
    Segment f P.region a m ∧ ∀ j ≤ m, P.coord (f^[j] a) = P.coord a + j := by
  -- BEGIN PROOF
  constructor
  · intro j hj
    rw [he j hj]
    exact P.covers (hb j hj)
  · intro j hj
    rw [he j hj]
    exact P.right (hb j hj)
  -- END PROOF

end LeanLibrary.PetalProjection
