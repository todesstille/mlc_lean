module

public import LeanLibrary.ComplexDynamics.WindowSide.Defs

public section

namespace LeanLibrary.WindowSide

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

theorem window_inside {g : ℂ → ℂ} {c x : ℂ} {a b w : ℝ} {S : Set ℂ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < b) (hb : b < a+1)
    (hs : IsPreconnected S)
    (ho : Disjoint S (frontier (raySector g x (direction a) (direction b))))
    (hi : angularWindow g a (a+w) ⊆ S)
    (hm : (angularWindow g a (a+w) ∩ angularWindow g a b).Nonempty) :
    S ⊆ raySector g x (direction a) (direction b) := by
  -- BEGIN PROOF
  have hd := direction_width ha hb
  have hf := (sector_domain h hd).2
  rw [hf] at ho
  have hsub : S ⊆ offPair g (direction a) (direction b) x := by
    intro z hz
    by_contra hn
    exact Set.disjoint_left.mp ho hz hn
  obtain ⟨z, hw, he⟩ := hm
  have hc : raySector g x (direction a) (direction b) ∩ outside c = angularWindow g a b :=
    sector_chart h ha hb
  rw [← hc] at he
  exact sector_containment h hd hs hsub ⟨z, hi hw, he.1⟩
  -- END PROOF

end LeanLibrary.WindowSide
