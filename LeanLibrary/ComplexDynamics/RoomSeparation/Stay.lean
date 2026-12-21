module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Defs

public section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

theorem stay_in_side {g : ℂ → ℂ} {c x u v a : ℂ} {d : ℝ} {S : Set ℂ}
    (h : Cut c g x u v) (hd : angularWidth u v d) (hs : IsPreconnected S)
    (hf : S ⊆ filled c) (hx : x ∉ S) (ha : a ∈ S) (hr : a ∈ raySector g x u v) :
    S ⊆ raySector g x u v := by
  -- BEGIN PROOF
  refine sector_containment h.pair hd hs ?_ ⟨a, ha, hr⟩
  intro z hz
  exact filled_off_pair h.pair.left h.pair.right (hf hz) (fun he => hx (he ▸ hz))
  -- END PROOF

end LeanLibrary.RoomSeparation
