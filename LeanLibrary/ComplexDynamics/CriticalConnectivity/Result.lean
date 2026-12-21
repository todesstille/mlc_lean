module

public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Root
public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Two
public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Separate
public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Images
public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Disconnect
public import LeanLibrary.ComplexDynamics.CriticalConnectivity.Image

public section
noncomputable section

namespace LeanLibrary.CriticalConnectivity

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
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua
open LeanLibrary.ReturnHeights
open LeanLibrary.ReturnIntersection
open LeanLibrary.FiniteBoundary
open LeanLibrary.FullTrappedSet
open LeanLibrary.FullCompactLog

variable {K : Set ℂ} {c : ℂ}

theorem split_preimage (hk : IsCompact K) (hf : IsPreconnected Kᶜ)
    (hc : c ∉ K) (hn : K.Nonempty) :
    ¬IsPreconnected ((quadraticMap c) ⁻¹' K) := by
  obtain ⟨R,hR⟩ := root_from_log (full_compact_log hk hf hc)
  obtain ⟨ha,hb⟩ := root_compacts hR hk
  exact two_closed_parts (root_preimages hR) (root_disjoint hR) ha.isClosed hb.isClosed
    (hn.image _) (hn.image _)

theorem preimage_connected_iff (hk : IsCompact K) (hf : IsPreconnected Kᶜ) :
    IsConnected ((quadraticMap c) ⁻¹' K) ↔ IsConnected K ∧ c ∈ K := by
  constructor
  · intro hs
    have hi := quadratic_image hs
    exact ⟨hi,by
      by_contra hn
      exact split_preimage hk hf hn hi.nonempty hs.isPreconnected⟩
  · exact fun h => connected_quadratic_preimage h.1.isPreconnected h.2

end LeanLibrary.CriticalConnectivity
