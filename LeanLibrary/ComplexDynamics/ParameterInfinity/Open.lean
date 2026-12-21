module

public import LeanLibrary.ComplexDynamics.ParameterInfinity.Defs

public section

namespace LeanLibrary.ParameterInfinity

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
open LeanLibrary.ParameterAnalyticity

theorem domain_open (hs : ball (0 : ℂ) (1/2) ⊆ exteriorDomain) : IsOpen exteriorDomain := by
  -- BEGIN PROOF
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  by_cases he : w = 0
  · subst w
    exact mem_of_superset (ball_mem_nhds _ (by norm_num)) hs
  · have hw' : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
    have hn := escaping_open.mem_nhds (hw'.resolve_left he)
    exact ((continuousAt_inv₀ he).tendsto.eventually hn).mono fun _ hz => Or.inr hz
  -- END PROOF

end LeanLibrary.ParameterInfinity
