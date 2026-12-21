module

public import LeanLibrary.ComplexDynamics.WindowTransport.One
public import LeanLibrary.ComplexDynamics.WindowTransport.Two
public import LeanLibrary.ComplexDynamics.WindowTransport.Windows
public import LeanLibrary.ComplexDynamics.WindowTransport.Continuous
public import LeanLibrary.ComplexDynamics.WindowTransport.Choose
public import LeanLibrary.ComplexDynamics.WindowTransport.Constant

public section
noncomputable section

namespace LeanLibrary.WindowTransport

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree
open LeanLibrary.MovingReturnBoundary
open LeanLibrary.SectorExterior LeanLibrary.ParameterRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ExteriorWitness
open LeanLibrary.SectorCoordinates
open LeanLibrary.DiskRadical

theorem transport_windows {c d x y v w z : ℂ} {a b : ℝ} {m : ℕ} {U V : Set ℂ}
    (h : MarkedReturn c a b m x y U) (k : MarkedReturn d a b m v w V)
    (hz : z ∈ puncturedBall) :
    externalPoint (seriesAt c) z ∈ U ↔ externalPoint (seriesAt d) z ∈ V := by
  rw [in_by_windows h hz,in_by_windows k hz]
  apply transport_both h.gap.landing.left.chart k.gap.landing.left.chart
  intro i j g f e he hi
  exact transport_one he hz hi

end LeanLibrary.WindowTransport
