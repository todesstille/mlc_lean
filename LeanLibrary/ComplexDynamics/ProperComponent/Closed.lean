module

public import LeanLibrary.ComplexDynamics.ProperComponent.Defs

public section

namespace LeanLibrary.ProperComponent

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

theorem proper_closure {f : ℂ → ℂ} {U V : Set ℂ} {z : ℂ} (hf : ContinuousAt f z) (ho : IsOpen V)
    (hp : ∀ K ⊆ V, IsCompact K → IsCompact (pullDomain f U K))
    (hz : z ∈ closure U) (hy : f z ∈ V) : z ∈ U := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hy)
  have hc := hp (closedBall (f z) (r / 2))
    ((closedBall_subset_ball (by linarith)).trans hball) (isCompact_closedBall _ _)
  have hn : f ⁻¹' closedBall (f z) (r / 2) ∈ 𝓝[U] z :=
    nhdsWithin_le_nhds (hf (closedBall_mem_nhds _ (by linarith)))
  have hz' : z ∈ closure (pullDomain f U (closedBall (f z) (r / 2))) := by
    rw [mem_closure_iff_nhdsWithin_neBot, pullDomain, nhdsWithin_inter_of_mem' hn]
    exact mem_closure_iff_nhdsWithin_neBot.mp hz
  rw [hc.isClosed.closure_eq] at hz'
  exact hz'.1
  -- END PROOF

end LeanLibrary.ProperComponent
