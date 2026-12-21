module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Defs

public section

namespace LeanLibrary.ParameterAnalyticity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots

theorem eventual_slit {c : ℂ} (ht : Tendsto (fun p : ℕ × ℂ => orbitProduct p.1 p.2) (around c) (𝓝 1)) :
    ∃ V ∈ 𝓝 c, ∀ᶠ n : ℕ in atTop, ∀ z ∈ V, orbitProduct n z ∈ slitPlane := by
  -- BEGIN PROOF
  have hs : {p : ℕ × ℂ | orbitProduct p.1 p.2 ∈ slitPlane} ∈ atTop ×ˢ 𝓝 c :=
    ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  exact Filter.mem_prod_iff_right.mp hs
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
