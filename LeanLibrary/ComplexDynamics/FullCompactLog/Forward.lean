module

public import LeanLibrary.ComplexDynamics.FullCompactLog.Defs

public section

namespace LeanLibrary.FullCompactLog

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

theorem move_log {K : Set ℂ} {a b : ℂ} (h : logAround K a)
    (hr : ∀ z ∈ K, z ≠ a ∧ 0 < ((z-b)/(z-a)).re) : logAround K b := by
  -- BEGIN PROOF
  obtain ⟨L, hL, he⟩ := h
  have ha (z : ℂ) (hz : z ∈ K) : AnalyticAt ℂ (fun w : ℂ => (w - b) / (w - a)) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_div
      (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr (hr z hz).1)
  have hs (z : ℂ) (hz : z ∈ K) : (z - b) / (z - a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hr z hz).2)
  refine ⟨fun z => L z + Complex.log ((z - b) / (z - a)), ?_, ?_⟩
  · intro z hz
    exact (hL z hz).fun_add ((ha z hz).clog (hs z hz))
  · intro z hz
    filter_upwards [he z hz, (ha z hz).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (hs z hz))] with w hw hw'
    have hne := Complex.slitPlane_ne_zero hw'
    have hd : w - a ≠ 0 := fun hzero => hne (by simp [hzero])
    rw [Complex.exp_add, hw, Complex.exp_log hne, mul_comm, div_mul_cancel₀ _ hd]
  -- END PROOF

end LeanLibrary.FullCompactLog
