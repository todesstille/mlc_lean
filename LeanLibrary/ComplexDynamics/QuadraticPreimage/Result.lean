module

public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Open
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Onto
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Fibers
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Cover
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Intersect
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Centered
public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Compact

public section
noncomputable section

namespace LeanLibrary.QuadraticPreimage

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} {S : Set ℂ}

theorem connected_quadratic_preimage (hs : IsPreconnected S) (hc : c ∈ S) :
    IsConnected ((quadraticMap c) ⁻¹' S) := by
  have hz : (0:ℂ) ∈ (quadraticMap c) ⁻¹' S := by simpa [quadraticMap] using hc
  refine ⟨⟨0,hz⟩,?_⟩
  intro A B ha hb hi hm hn
  rcases hi hz with h | h
  · exact image_overlap (quadratic_fiber c) (center_overlap hc hs (quadratic_open c)
      ha hb (image_cover (quadratic_onto c) hi) h hn)
  · rw [inter_comm A B]
    rw [union_comm] at hi
    exact image_overlap (quadratic_fiber c) (center_overlap hc hs (quadratic_open c)
      hb ha (image_cover (quadratic_onto c) hi) h hm)

theorem critical_domain (h : LandingPair c g x u v) (hd : angularWidth u v d) (hs : d < 1/2) :
    IsConnected (criticalPiece c g x u v) ∧ IsOpen (criticalPiece c g x u v) := by
  have k := reverse_data (next_pair h)
  have he := (sector_domain k (width_reverse (double_width hd hs))).1
  exact ⟨connected_quadratic_preimage he.isPreconnected (critical_branch h hd hs).1,
    (sector_is_open k).preimage (show Continuous (quadraticMap c) by unfold quadraticMap; fun_prop)⟩

end LeanLibrary.QuadraticPreimage
