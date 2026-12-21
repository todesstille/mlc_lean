module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Range
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Compact
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Norm
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Interior
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Equation
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Continuous
public import LeanLibrary.ComplexDynamics.ParameterContinuity.Product

public section
noncomputable section

namespace LeanLibrary.ParameterContinuity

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

variable {c z : ℂ} {b : ℕ → ℂ}

theorem identify_limit (hc : c ∈ escapingParameters) (hb : Tendsto b atTop (𝓝 c))
    (hz : Tendsto (fun n => criticalCoord (b n)) atTop (𝓝 z)) :
    z = criticalCoord c := by
  have he := escape_eventually hb hc
  have hm := critical_limit_mem hc (critical_limit_norm hb he hz)
  exact critical_unique hm (critical_limit_eq hb he hz hm)

theorem critical_continuous (hc : c ∈ escapingParameters) : ContinuousAt criticalCoord c := by
  apply seq_continuous
  intro b hb
  apply all_subsequences
  intro ns hns
  obtain ⟨z,s,hs,hz⟩ := critical_subsequence (b := b ∘ ns) (escape_eventually (hb.comp hns) hc)
  have he := identify_limit (b := (b ∘ ns) ∘ s) hc ((hb.comp hns).comp hs.tendsto_atTop) hz
  exact ⟨s,he ▸ hz⟩

theorem parameter_continuous (hc : c ∈ escapingParameters) : ContinuousAt parameterCoord c :=
  coord_continuous (critical_continuous hc)

end LeanLibrary.ParameterContinuity
