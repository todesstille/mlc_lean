module

public import LeanLibrary.ComplexDynamics.SectorCuts.Lift
public import LeanLibrary.ComplexDynamics.SectorCuts.Reverse
public import LeanLibrary.ComplexDynamics.SectorCuts.Opposite
public import LeanLibrary.ComplexDynamics.SectorCuts.Partition
public import LeanLibrary.ComplexDynamics.SectorCuts.Crossing
public import LeanLibrary.ComplexDynamics.SectorCuts.Touch

public section
noncomputable section

namespace LeanLibrary.SectorCuts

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} {S : Set ℂ}

theorem sector_domain (h : LandingPair c g x u v) (hd : angularWidth u v d) :
    IsConnected (raySector g x u v) ∧ frontier (raySector g x u v) = (offPair g u v x)ᶜ := by
  obtain ⟨a,rfl,rfl⟩ := pair_angles h hd
  have ha : a < a+d := lt_add_of_pos_right _ hd.1
  have hb : a+d < a+1 := by linarith [hd.2.1]
  exact ⟨sector_connected h ha hb,sector_frontier h ha hb⟩

theorem sector_closed_side (h : LandingPair c g x u v) (hd : angularWidth u v d) :
    closure (raySector g x u v) = (raySector g x v u)ᶜ :=
  cut_boundary (sector_split h hd) (sector_disjoint _ _ _ _) (sector_domain h hd).2

theorem sector_containment (h : LandingPair c g x u v) (hd : angularWidth u v d)
    (hs : IsPreconnected S) (hi : S ⊆ offPair g u v x)
    (hn : (S ∩ raySector g x u v).Nonempty) : S ⊆ raySector g x u v :=
  cut_connected hs hi (sector_split h hd) (sector_is_open h)
    (sector_is_open (reverse_data h)) (sector_disjoint _ _ _ _) hn

end LeanLibrary.SectorCuts
