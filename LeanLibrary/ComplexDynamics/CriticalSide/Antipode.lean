module

public import LeanLibrary.ComplexDynamics.CriticalSide.Defs

public section

namespace LeanLibrary.CriticalSide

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
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift

theorem closed_antipode {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : Cut c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    ∀ z ∈ closure (raySector g x u v), -z ∈ raySector g x v u := by
  -- BEGIN PROOF
  have hn : MapsTo (fun z : ℂ => -z) (raySector g x u v) (raySector g (-x) (-u) (-v)) := by
    intro z hz
    rw [reflected_sector h.pair]
    change -(-z) ∈ raySector g x u v
    simpa only [neg_neg] using hz
  have hc := hn.closure continuous_neg
  intro z hz
  rw [← compl_compl (raySector g x v u), ← sector_closed_side h.pair hd]
  exact Set.disjoint_right.mp (separated_sheets h.pair hd hs) (hc hz)
  -- END PROOF

end LeanLibrary.CriticalSide
