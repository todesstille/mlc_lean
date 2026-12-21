module

public import LeanLibrary.ComplexDynamics.DisjointSheets.Cross
public import LeanLibrary.ComplexDynamics.DisjointSheets.Boundary
public import LeanLibrary.ComplexDynamics.DisjointSheets.Closure
public import LeanLibrary.ComplexDynamics.DisjointSheets.Interior
public import LeanLibrary.ComplexDynamics.DisjointSheets.Meet
public import LeanLibrary.ComplexDynamics.DisjointSheets.Connected

public section
noncomputable section

namespace LeanLibrary.DisjointSheets

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent

variable {g : ℂ → ℂ} {c x y u v r s : ℂ} {d : ℝ}

theorem separated_boundaries (h : LandingPair c g x u v) (k : LandingPair c g y r s)
    (hn : x ≠ y) : Disjoint (offPair g u v x)ᶜ (offPair g r s y)ᶜ := by
  have hi := pair_off_pair h k hn (fun _ hw _ ht => other_ray_off h hw hn ht)
  exact Set.disjoint_left.mpr (fun _ ha hb => ha (hi hb))

theorem separated_sheets (h : LandingPair c g x u v) (hd : angularWidth u v d) (hs : d < 1/2) :
    Disjoint (closure (raySector g x u v)) (closure (raySector g (-x) (-u) (-v))) := by
  have k := antipodal_pair h
  refine closure_separation (sector_is_open h) (sector_is_open k)
    (interior_sheets h hd hs) ?_
  rw [(sector_domain h hd).2,(sector_domain k (width_neg hd)).2]
  exact separated_boundaries h k (opposite_tip h.nonzero)

end LeanLibrary.DisjointSheets
