module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayBarrier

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

def barrier (f : ℂ → ℂ) (x : ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ sphere x r, r < dist (f z) x
def follows (f : ℂ → ℂ) (γ : ℝ → ℂ) (D : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → f (γ t) = γ (D*t)
def arcInside (γ : ℝ → ℂ) (x : ℂ) (r s D : ℝ) : Prop :=
  ∀ t ∈ Icc s (D*s), γ t ∈ ball x r

end LeanLibrary.RayBarrier
