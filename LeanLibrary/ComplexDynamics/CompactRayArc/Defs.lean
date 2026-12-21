module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactRayArc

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

def traceSet (u : ℂ) (S : Set ℝ) : Set (ℂ × ℂ) :=
  (fun p : ℂ × ℝ => (p.1,rayAt u p)) '' (mandelbrotSet ×ˢ S)
def badParameters (u : ℂ) (S : Set ℝ) (V : Set ℂ) :=
  Prod.fst '' (traceSet u S ∩ (Prod.snd ⁻¹' Vᶜ))

end LeanLibrary.CompactRayArc
