module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem all_interior {c : ℂ} {S : Set ℂ} (ho : IsOpen S) (hi : S ⊆ filled c)
    (hz : (0 : ℂ) ∈ S) (hm : MapsTo (quadraticMap c) S S) (n : ℕ) :
    (quadraticMap c)^[n] 0 ∈ interior (filled c) := by
  -- BEGIN PROOF
  exact interior_maximal hi ho (hm.iterate n hz)
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
