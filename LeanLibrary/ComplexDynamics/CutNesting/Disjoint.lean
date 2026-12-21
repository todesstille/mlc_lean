module

public import LeanLibrary.ComplexDynamics.CutNesting.Defs

public section

namespace LeanLibrary.CutNesting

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

theorem line_avoids {g : ℂ → ℂ} {x u v y r s : ℂ}
    (hx : (offPair g u v x)ᶜ ⊆ raySector g y s r)
    (hc : closure (raySector g y r s) = (raySector g y s r)ᶜ) :
    closure (raySector g y r s) ⊆ offPair g u v x := by
  -- BEGIN PROOF
  rw [hc]
  exact compl_subset_comm.mp hx
  -- END PROOF

end LeanLibrary.CutNesting
