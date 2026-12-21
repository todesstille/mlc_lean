module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Choice
public import LeanLibrary.ComplexDynamics.CanonicalRays.Unique
public import LeanLibrary.ComplexDynamics.CanonicalRays.Sequence
public import LeanLibrary.ComplexDynamics.CanonicalRays.Subtype
public import LeanLibrary.ComplexDynamics.CanonicalRays.Parameter
public import LeanLibrary.ComplexDynamics.CanonicalRays.Product
public import LeanLibrary.ComplexDynamics.CanonicalRays.Compose

public section
noncomputable section

namespace LeanLibrary.CanonicalRays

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability

theorem continuous_externalAt : ContinuousOn externalAt (mandelbrotSet ×ˢ puncturedBall) :=
  joint_continuous (fun _ hx _ hp hl => joint_sequence (fun _ hc => chosen_chart hc) hx hp hl)

theorem continuous_rayAt {u : ℂ} (hu : ‖u‖ = 1) :
    ContinuousOn (rayAt u) (mandelbrotSet ×ˢ Ioi 0) :=
  ray_continuity continuous_externalAt (argument_continuous u) (argument_maps hu)

end LeanLibrary.CanonicalRays
