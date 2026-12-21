module

public import LeanLibrary.ComplexDynamics.FourRayTips.Defs

public section

namespace LeanLibrary.FourRayTips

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

theorem four_edge_closure {g : ℂ → ℂ} {c : ℂ} {a b a' b' t r : ℝ} {U : Set ℂ}
    (h : ExteriorChart c g) (ha : a < a') (hb : b' < b)
    (he : U ∩ outside c = angularWindow g a a' ∪ angularWindow g b' b)
    (ht : t ∈ ({a,b,a',b'} : Set ℝ)) (hr : 0 < r) :
    dynRay g (direction t) r ∈ closure U := by
  -- BEGIN PROOF
  have hl : angularWindow g a a' ⊆ U := by
    intro z hz
    have hz' : z ∈ U ∩ outside c := he.symm ▸
      (Or.inl hz : z ∈ angularWindow g a a' ∪ angularWindow g b' b)
    exact hz'.1
  have hh : angularWindow g b' b ⊆ U := by
    intro z hz
    have hz' : z ∈ U ∩ outside c := he.symm ▸
      (Or.inr hz : z ∈ angularWindow g a a' ∪ angularWindow g b' b)
    exact hz'.1
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with ht | ht | ht | ht
  · exact closure_mono hl (window_endpoints h ha (Or.inl ht) hr)
  · exact closure_mono hh (window_endpoints h hb (Or.inr ht) hr)
  · exact closure_mono hl (window_endpoints h ha (Or.inr ht) hr)
  · exact closure_mono hh (window_endpoints h hb (Or.inl ht) hr)
  -- END PROOF

end LeanLibrary.FourRayTips
