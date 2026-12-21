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

theorem far_log {K : Set ℂ} (hk : IsCompact K) : ∃ a : ℂ, a ∉ K ∧ logAround K a := by
  -- BEGIN PROOF
  obtain ⟨R, _, hR⟩ := hk.isBounded.exists_pos_norm_le
  let a : ℂ := -((R + 1 : ℝ) : ℂ)
  have hslit (z : ℂ) (hz : z ∈ K) : z - a ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    dsimp only [a]
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1, hR z hz]
  refine ⟨a, fun ha => Complex.slitPlane_ne_zero (hslit a ha) (sub_self a),
    fun z => Complex.log (z - a), ?_, ?_⟩
  · intro z hz
    exact (analyticAt_id.fun_sub analyticAt_const).clog (hslit z hz)
  · intro z hz
    have hc : ContinuousAt (fun w : ℂ => w - a) z :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.mem_nhds (hslit z hz))] with w hw
    exact Complex.exp_log (Complex.slitPlane_ne_zero hw)
  -- END PROOF

end LeanLibrary.FullCompactLog
