module

public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Montel
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Bound
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Shift
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Equation
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Continue
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Origin
public import LeanLibrary.ComplexDynamics.HighSeriesLimit.Uniqueness

public section
noncomputable section

namespace LeanLibrary.HighSeriesLimit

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

theorem high_exists (c : ℂ) : ∃ g, HighSeries c g := by
  obtain ⟨F,h⟩ := high_chain c
  obtain ⟨s,g,hl⟩ := bounded_subsequence (fun n => (h.valid n).analytic)
    (fun n => (h.valid n).bounded)
  have he := high_continue (c := c) hl.analytic (fun z hz =>
    high_identity h hl (seed_invariant hz).1 (high_shift h hl hz))
  exact ⟨g,hl.analytic,high_limit_one h hl he,bounded_limit (fun n => (h.valid n).bounded) hl,he⟩

end LeanLibrary.HighSeriesLimit
