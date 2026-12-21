module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingReturnBoundary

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

structure MarkedReturn (c : ℂ) (a b : ℝ) (m : ℕ) (x y : ℂ) (U : Set ℂ) : Prop where
  gap : CharacteristicGap c (seriesAt c) x a b m
  repels : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖
  piece : FourRayReturn c (seriesAt c) x a b m U y

def FourEnds (c : ℂ) (a b : ℝ) (m : ℕ) (x y : ℂ) :=
  endTrace c (direction a) x ∪ endTrace c (direction b) x ∪
    (endTrace c (direction (leftInner a b m)) y ∪ endTrace c (direction (rightInner a b m)) y)

end LeanLibrary.MovingReturnBoundary
