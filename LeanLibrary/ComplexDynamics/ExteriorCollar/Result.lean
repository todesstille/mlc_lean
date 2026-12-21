module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Positive
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Continuity
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Square
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Radius
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Bound
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Gap
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Inclusion
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Domain
public import LeanLibrary.ComplexDynamics.ExteriorCollar.Chart

public section
noncomputable section

namespace LeanLibrary.ExteriorCollar

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer

variable {c : ℂ} {U : Set ℂ} {g H : ℂ → ℂ}

theorem collar_exists (h : ExternalSeries c g) (ho : IsOpen U) (hu : filled c ⊆ U) :
    ∃ T : ℝ, 0 < T ∧ MapsTo (externalPoint g) (collar T) U := by
  obtain ⟨T,ht,hg⟩ := compact_gap ho hu (4 * Real.exp 1)
  exact ⟨min T 1,lt_min ht one_pos,
    collar_inclusion h (fun _ hz => collar_bound h hz (depth_radius hz)) hg⟩

theorem transported_collar (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g)
    (p : GermData c U H) : ∃ T, CollarMap T (transport g H) := by
  obtain ⟨T,ht,hu⟩ := collar_exists h.toExternalSeries p.openSet p.contains
  exact ⟨T,map_on_collar hc h p ht hu⟩

end LeanLibrary.ExteriorCollar
