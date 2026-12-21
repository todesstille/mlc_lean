module

public import LeanLibrary.ComplexDynamics.ParabolicLanding.Result
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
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

def argumentInterval := Icc (-Real.pi) Real.pi
def anglePoint (t : ℝ) := Complex.exp ((t : ℂ)*Complex.I)

end LeanLibrary.JuliaLocalConnectivity
