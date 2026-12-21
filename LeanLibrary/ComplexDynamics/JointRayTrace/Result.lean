module

public import LeanLibrary.ComplexDynamics.JointRayTrace.Ends
public import LeanLibrary.ComplexDynamics.JointRayTrace.Uniform
public import LeanLibrary.ComplexDynamics.JointRayTrace.Limit
public import LeanLibrary.ComplexDynamics.JointRayTrace.Product
public import LeanLibrary.ComplexDynamics.JointRayTrace.Edge
public import LeanLibrary.ComplexDynamics.JointRayTrace.Inside

public section
noncomputable section

namespace LeanLibrary.JointRayTrace

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior

variable {g : ℂ → ℂ} {c : ℂ}

theorem continuous_family (h : ContinuousLanding c g) (ht : uniformTails g) :
    Continuous (closedFamily g) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,s⟩
  by_cases hs : s = 1
  · subst s
    exact continuous_edge (value_at_edge h.continuous (fun _ he => tail_in_radius ht he) u)
      (closed_product (every_end h))
  · exact continuous_radial h hs

end LeanLibrary.JointRayTrace
