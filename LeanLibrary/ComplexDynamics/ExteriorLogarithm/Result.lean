module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Closed
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Inside
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Complement
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Factor
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Continuous
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Avoid
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Logarithm
public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Algebra

public section
noncomputable section

namespace LeanLibrary.ExteriorLogarithm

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

variable {c x : ℂ} {g : ℂ → ℂ}

theorem disk_log_exists (h : ExternalSeries c g) (hx : x ∈ filled c) :
    ∃ B, diskLog g x B := by
  have he := fun z (hz : z ∈ puncturedBall) => numerator_eq hz g x
  have hn := numerator_nonzero h hx he (fun _ hw => outside_iff.mp hw)
  exact log_numerator (numerator_continuous h x) hn he

end LeanLibrary.ExteriorLogarithm
