module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem same_child {q : ℕ} {S T : Set ℂ} {c : ℂ} (hs : IsComponent q S) (ht : IsComponent q T)
    (hc : c ∈ closure S) (hc' : c ∈ closure T) : S = T := by
  -- BEGIN PROOF
  by_contra hn
  exact Set.disjoint_left.mp (closure_disjoint hs ht hn) hc hc'
  -- END PROOF

end LeanLibrary.RationalAttachments
