module

public import LeanLibrary.ComplexDynamics.CriticalCut.Symmetry
public import LeanLibrary.ComplexDynamics.CriticalCut.Turns
public import LeanLibrary.ComplexDynamics.CriticalCut.Equality
public import LeanLibrary.ComplexDynamics.CriticalCut.Both
public import LeanLibrary.ComplexDynamics.CriticalCut.Second
public import LeanLibrary.ComplexDynamics.CriticalCut.Union
public import LeanLibrary.ComplexDynamics.CriticalCut.Branches

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ}

theorem reflected_sector (h : LandingPair c g x u v) :
    raySector g (-x) (-u) (-v) = {y | -y ∈ raySector g x u v} :=
  antipodal_sector (antipodal_log h.left) (antipodal_log h.right)

theorem critical_cut (h : LandingPair c g x u v) (hd : angularWidth u v d) (hs : d < 1/2) :
    criticalPiece c g x u v =
      (closure (raySector g x u v) ∪ closure (raySector g (-x) (-u) (-v)))ᶜ := by
  rw [sector_closed_side h hd,sector_closed_side (antipodal_pair h) (width_neg hd),
    reflected_sector (reverse_data h)]
  ext y
  simp only [mem_compl_iff,mem_union,mem_setOf_eq,not_or,not_not]
  exact central_criterion h hd hs

theorem two_sheets (h : LandingPair c g x u v) (hd : angularWidth u v d) (hs : d < 1/2) :
    ConformalStep c (raySector g x u v) (raySector g (quadraticMap c x) (u^2) (v^2)) ∧
    ConformalStep c (raySector g (-x) (-u) (-v)) (raySector g (quadraticMap c x) (u^2) (v^2)) ∧
    (quadraticMap c) ⁻¹' raySector g (quadraticMap c x) (u^2) (v^2) =
      raySector g x u v ∪ raySector g (-x) (-u) (-v) :=
  ⟨small_sector_map h hd hs,other_sheet (antipodal_pair h) hd hs,
    (all_sheets h hd hs).trans (congrArg (fun S => raySector g x u v ∪ S) (reflected_sector h).symm)⟩

end LeanLibrary.CriticalCut
