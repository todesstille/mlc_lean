module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Defs

public section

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

theorem bad_closed {u : ℂ} {S : Set ℝ} {V : Set ℂ} (ht : IsCompact (traceSet u S)) (ho : IsOpen V) :
    IsClosed (badParameters u S V) := by
  -- BEGIN PROOF
  exact ((ht.inter_right (ho.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  -- END PROOF

end LeanLibrary.CompactRayArc
