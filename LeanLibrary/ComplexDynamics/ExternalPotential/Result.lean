module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Limit
public import LeanLibrary.ComplexDynamics.ExternalPotential.Error
public import LeanLibrary.ComplexDynamics.ExternalPotential.Eventually
public import LeanLibrary.ComplexDynamics.ExternalPotential.Scale
public import LeanLibrary.ComplexDynamics.ExternalPotential.Ratio
public import LeanLibrary.ComplexDynamics.ExternalPotential.Approx
public import LeanLibrary.ComplexDynamics.ExternalPotential.Identity
public import LeanLibrary.ComplexDynamics.ExternalPotential.Continuous
public import LeanLibrary.ComplexDynamics.ExternalPotential.Zero
public import LeanLibrary.ComplexDynamics.ExternalPotential.Radius

public section
noncomputable section

namespace LeanLibrary.ExternalPotential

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

variable {g : ℂ → ℂ} {c w z : ℂ}

theorem exact_potential (h : ExternalSeries c g) (hz : z ∈ puncturedBall) :
    potential c (externalPoint g z) = -Real.log ‖z‖ := by
  apply green_limit (term_limit (numerator_limit h hz))
  filter_upwards [large_values h hz] with n hn
  exact (green_in_chart h hz n).trans (log_quotient hz hn (log_square_iter z n))

theorem coord_radius (h : ExteriorChart c g) (hw : w ∈ outside c) :
    ‖diskCoord g w‖ = Real.exp (-potential c w) := by
  apply exp_identity (coord_norm (coord_maps h) hw).1
  have he := exact_potential h.toExternalSeries (coord_maps h hw)
  rwa [(inverse_on h).2 hw] at he

end LeanLibrary.ExternalPotential
