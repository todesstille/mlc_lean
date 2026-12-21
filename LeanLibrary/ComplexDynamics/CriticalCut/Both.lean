module

public import LeanLibrary.ComplexDynamics.CriticalCut.Defs

public section

namespace LeanLibrary.CriticalCut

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

theorem central_criterion {g : ℂ → ℂ} {c x u v y : ℂ} {d : ℝ} (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    y ∈ criticalPiece c g x u v ↔ y ∈ raySector g x v u ∧ -y ∈ raySector g x v u := by
  -- BEGIN PROOF
  change quadraticMap c y ∈ raySector g (quadraticMap c x) (v^2) (u^2) ↔ _
  have hn : quadraticMap c (-y) = quadraticMap c y := by simp [quadraticMap_def]
  have k := next_pair h
  constructor
  · intro hy
    have hoff := hy
    rw [reverse_sector] at hoff
    obtain ⟨hl, hr⟩ := (double_domain h k y).mp hoff.1
    have hlarge (w : ℂ) (hw : w ∈ offPair g u v x)
        (he : quadraticMap c w = quadraticMap c y) : w ∈ raySector g x v u := by
      rw [sector_split h hd] at hw
      refine hw.resolve_left fun hm => ?_
      have hf := sector_forward h hd hs hm
      rw [he] at hf
      exact Set.disjoint_left.mp (sector_disjoint g (quadraticMap c x) (u^2) (v^2)) hf hy
    exact ⟨hlarge y hl rfl, hlarge (-y) hr hn⟩
  · rintro ⟨hy, hny⟩
    rw [reverse_sector] at hy hny ⊢
    refine ⟨(double_domain h k y).mpr ⟨hy.1, hny.1⟩, ?_⟩
    change 0 < separation g (u^2) (v^2) (quadraticMap c x) (quadraticMap c y)
    rw [double_separation h k hy.1 hny.1]
    exact add_pos hy.2 hny.2
  -- END PROOF

end LeanLibrary.CriticalCut
