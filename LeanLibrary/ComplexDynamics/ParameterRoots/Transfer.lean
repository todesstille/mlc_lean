module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Defs

public section

namespace LeanLibrary.ParameterRoots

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

theorem analytic_root_power {n : ℕ} {c : ℂ} (hn : criticalIter n c ≠ 0)
    (he : ∀ᶠ z in 𝓝 c, orbitRoot n z ^ ((2:ℕ)^n) = (criticalIter n z)⁻¹) :
    AnalyticAt ℂ ((fun w : ℂ => w ^ ((2:ℕ)^n)) ∘ orbitRoot n) c := by
  -- BEGIN PROOF
  exact ((orbit_analytic n c (mem_univ c)).inv hn).congr (he.mono fun _ hz => hz.symm)
  -- END PROOF

end LeanLibrary.ParameterRoots
