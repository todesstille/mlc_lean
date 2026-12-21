module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem nested_hulls {K : ℕ → Set ℂ} (ha : Antitone K) :
    Antitone (fun i => filledHull (K i)) := by
  -- BEGIN PROOF
  intro i j hij
  exact filledHull_mono (ha hij)
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
