module

public import LeanLibrary.ComplexDynamics.FiniteBoundary.Outside
public import LeanLibrary.ComplexDynamics.FiniteBoundary.Connected
public import LeanLibrary.ComplexDynamics.FiniteBoundary.Plane
public import LeanLibrary.ComplexDynamics.FiniteBoundary.Punctures
public import LeanLibrary.ComplexDynamics.FiniteBoundary.Relative
public import LeanLibrary.ComplexDynamics.FiniteBoundary.Difference

public section
noncomputable section

namespace LeanLibrary.FiniteBoundary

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U B : Set ℂ}

theorem connected_exterior (h : ExteriorChart c g) : IsConnected (outside c) := by
  rw [outside_parameterization h]
  exact outside_chart_connected h

theorem no_exit (h : ClosedReturn c g x a b m U y)
    (ho : IsOpen B) (hi : B ⊆ filled c) (hb : frontier B ⊆ closure U) :
    B ⊆ closure U := by
  have hf := filled_tips h.gap h.result
  obtain ⟨w,hw⟩ := (connected_exterior h.gap.landing.left.chart).nonempty
  have he : (filled c)ᶜ.Nonempty := ⟨w,outside_iff.mp hw⟩
  obtain ⟨hw',hd⟩ := difference_witness hi hf he
  have hn := finite_boundary_empty (ho.inter isClosed_closure.isOpen_compl)
    (boundary_difference ho hi (filled_compact c).isClosed hb hf)
    hw' (remove_pair_connected x y) hd
  intro z hz
  by_contra ht
  have hm : z ∈ B ∩ (closure U)ᶜ := ⟨hz,ht⟩
  rw [hn] at hm
  exact hm

end LeanLibrary.FiniteBoundary
