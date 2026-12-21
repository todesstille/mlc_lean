module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Neg
public import LeanLibrary.ComplexDynamics.ExternalEscape.EvenLocal
public import LeanLibrary.ComplexDynamics.ExternalEscape.Even
public import LeanLibrary.ComplexDynamics.ExternalEscape.Odd
public import LeanLibrary.ComplexDynamics.ExternalEscape.Successor
public import LeanLibrary.ComplexDynamics.ExternalEscape.Punctured
public import LeanLibrary.ComplexDynamics.ExternalEscape.Limit
public import LeanLibrary.ComplexDynamics.ExternalEscape.Iterate
public import LeanLibrary.ComplexDynamics.ExternalEscape.Escape
public import LeanLibrary.ComplexDynamics.ExternalEscape.Nonzero

public section
noncomputable section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

variable {c z : ℂ} {g : ℂ → ℂ}

theorem series_even (h : ExternalSeries c g) : ∀ z ∈ unitBall, g (-z) = g z :=
  even_analytic h.analytic (local_even h) (fun {_} => neg_unit)

theorem external_maps (h : ExternalSeries c g) :
    MapsTo (externalPoint g) puncturedBall (outside c) := by
  intro u hu
  have hd := square_iter_domain hu
  exact escape_from_pole (chart_at_infinity h).2.2 hd (square_iter_limit hu.1)
    (external_iterate h hu hd (fun n => square_succ n u))

theorem series_ne_zero (hc : c ∈ mandelbrotSet) (h : ExternalSeries c g)
    (hz : z ∈ puncturedBall) : externalPoint g z ≠ 0 :=
  outside_ne_zero hc (external_maps h hz)

end LeanLibrary.ExternalEscape
