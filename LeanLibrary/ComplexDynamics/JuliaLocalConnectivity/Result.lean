module

public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Parametrization
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Interval
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.IntervalCompact
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Composite
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Onto
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Quotient
public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Julia

public section
noncomputable section

namespace LeanLibrary.JuliaLocalConnectivity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.ParabolicTails
open LeanLibrary.BoundaryParametrization LeanLibrary.QuadraticRigidity LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParabolicRoots LeanLibrary.FixedRayCycle LeanLibrary.HyperbolicLanding
open LeanLibrary.ParabolicLanding
open LeanLibrary.HyperbolicComponents

variable {g : ℂ → ℂ} {c a : ℂ} {m : ℕ}

theorem julia_of_trace (h : ContinuousLanding c g) :
    LocallyConnectedSpace ↥(Dynamics.juliaSet (quadraticMap c)) := by
  obtain ⟨hc,he⟩ := angle_trace h angle_onto
  obtain ⟨F,hF,hs⟩ := trace_surjection hc he
  exact boundary_transfer (quotient_local interval_compact interval_local hF hs)

theorem hyperbolic_julia (hc : c ∈ locus m) :
    LocallyConnectedSpace ↥(Dynamics.juliaSet (quadraticMap c)) :=
  julia_of_trace (hyperbolic_trace hc)

theorem parabolic_julia (hc : c ∈ mandelbrotSet) (h : UnitReturn c a m) :
    LocallyConnectedSpace ↥(Dynamics.juliaSet (quadraticMap c)) :=
  julia_of_trace (parabolic_trace hc h)

end LeanLibrary.JuliaLocalConnectivity
