module

public import LeanLibrary.ComplexDynamics.ConformalPullback.One
public import LeanLibrary.ComplexDynamics.ConformalPullback.Zero
public import LeanLibrary.ComplexDynamics.ConformalPullback.Restrict
public import LeanLibrary.ComplexDynamics.ConformalPullback.Compose
public import LeanLibrary.ComplexDynamics.ConformalPullback.Inverse
public import LeanLibrary.ComplexDynamics.ConformalPullback.Compact
public import LeanLibrary.ComplexDynamics.ConformalPullback.Connected

public section
noncomputable section

namespace LeanLibrary.ConformalPullback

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

variable {f : ℂ → ℂ} {U V K S T : Set ℂ} {c : ℂ} {n : ℕ}

theorem compact_lift (h : ConformalOn f U V) (hk : IsCompact K) (hs : K ⊆ V) :
    IsCompact (pullDomain f U K) :=
  conformal_compact h (conformal_inverse h).continuousOn hk hs

theorem connected_lift (h : ConformalOn f U V) (hv : IsConnected V) : IsConnected U :=
  conformal_connected h (conformal_inverse h).continuousOn hv

theorem lift_iterate (h : ConformalStep c T V) (k : ConformalOn ((quadraticMap c)^[n]) S U)
    (hi : S ⊆ V) :
    ConformalOn ((quadraticMap c)^[n+1]) (pullDomain (quadraticMap c) T S) U := by
  rw [Function.iterate_succ]
  exact conformal_composition (pull_conformal (single_conformal h) hi k.source) k

end LeanLibrary.ConformalPullback
