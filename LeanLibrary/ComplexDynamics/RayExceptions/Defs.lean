module

public import LeanLibrary.ComplexDynamics.AnalyticLanding.Result
public import LeanLibrary.ComplexDynamics.ParabolicRoots.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayExceptions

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
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary

def exceptional (p : ℕ) (c : ℂ) : Prop :=
  ∃ (n : ℕ) (S : Set ℂ), n ∣ p ∧ IsRoot n S c

def rayRegular (p : ℕ) : Set ℂ := {c | c ∈ mandelbrotSet ∧ ¬ exceptional p c}
def periodicDirection (p : ℕ) (u : ℂ) : Prop := ‖u‖ = 1 ∧ squareIter p u = u

end LeanLibrary.RayExceptions
