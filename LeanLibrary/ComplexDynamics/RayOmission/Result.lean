module

public import LeanLibrary.ComplexDynamics.RayOmission.Strip
public import LeanLibrary.ComplexDynamics.RayOmission.Injective
public import LeanLibrary.ComplexDynamics.RayOmission.Depth
public import LeanLibrary.ComplexDynamics.RayOmission.Analytic
public import LeanLibrary.ComplexDynamics.RayOmission.Values
public import LeanLibrary.ComplexDynamics.RayOmission.Map
public import LeanLibrary.ComplexDynamics.RayOmission.Exclusion
public import LeanLibrary.ComplexDynamics.RayOmission.Small

public section
noncomputable section

namespace LeanLibrary.RayOmission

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
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk

variable {g : ℂ → ℂ} {c u : ℂ} {D t : ℝ} {m : ℕ}

theorem ray_omission (h : ExteriorChart c g) (hu : ‖u‖ = 1) (hd : 2 ≤ D)
    (ht : 0 < t) (hs : t*(2*D) < 1) (hm : 2 ≤ m) :
    ‖dynRay g u (D*t) - dynRay g u t‖ ≤
      probeCost D * ‖dynRay g u (D^m*t) - dynRay g u t‖ := by
  have hr := fun w (hw : w ∈ unitBall) => probe_depth hu hd ht hw
  have hi := arg_inj hu hd ht (fun _ hw => probe_strip hd ht hs hw)
  obtain ⟨ha,hj⟩ := window_regular h (fun _ hw => (hr _ hw).1) (arg_analytic u hd t) hi
  have he := disk_omission ha hj (probe_inside hd) (window_omits h hu hd ht hm hr)
  obtain ⟨h0,h1⟩ := window_values g u hd t
  rwa [h0,h1] at he

end LeanLibrary.RayOmission
