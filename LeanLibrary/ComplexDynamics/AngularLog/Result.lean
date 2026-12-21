module

public import LeanLibrary.ComplexDynamics.AngularLog.Difference
public import LeanLibrary.ComplexDynamics.AngularLog.Tube
public import LeanLibrary.ComplexDynamics.AngularLog.Branch
public import LeanLibrary.ComplexDynamics.AngularLog.Continuity
public import LeanLibrary.ComplexDynamics.AngularLog.Data
public import LeanLibrary.ComplexDynamics.AngularLog.Value

public section
noncomputable section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

variable {g : ℂ → ℂ} {c a b : ℂ} {u : Angle}

theorem angular_log_continuous (h : ContinuousLanding c g) (ht : uniformTails g)
    (ha : a ∈ filled c) (hu : u ∈ accessDomain g a) : ContinuousAt (angularLog g a) u := by
  have hc := difference_family (continuous_family h ht) a
  obtain ⟨hi,hn⟩ := difference_data h ha hu
  exact correction_continuous hc (hn 1) (branch_correction hc hi hn (ratio_tube hc hn))

end LeanLibrary.AngularLog
