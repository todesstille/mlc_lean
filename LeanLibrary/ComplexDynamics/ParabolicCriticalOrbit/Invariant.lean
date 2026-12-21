module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem petal_returns {c a u : ℂ} {m ν : ℕ} (C : Chart c a u ν m) :
    MapsTo ((quadraticMap c)^[m]) C.petal C.petal := by
  -- BEGIN PROOF
  rintro z ⟨W, hW, rfl⟩
  exact ⟨C.F W, C.coord.mapsTo hW, C.semi W hW⟩
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
