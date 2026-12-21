module

public import LeanLibrary.ComplexDynamics.RepellingBarrier.Defs

public section

namespace LeanLibrary.RepellingBarrier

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

theorem barrier_open (p : ℕ) (x : ℂ) (r : ℝ) :
    IsOpen {w : ℂ × ℂ | r < dist ((quadraticMap w.1)^[p] w.2) x} := by
  -- BEGIN PROOF
  exact isOpen_lt continuous_const
    ((LeanLibrary.HyperbolicComponents.joint_continuity p).1.dist continuous_const)
  -- END PROOF

end LeanLibrary.RepellingBarrier
