module

public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Equality
public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Outside
public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Periodic
public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Landing
public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Push
public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Intersect

public section
noncomputable section

namespace LeanLibrary.CharacteristicBoundary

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b r : ℝ} {m i : ℕ}

theorem orbit_avoids (h : CharacteristicGap c g x a b m) (hi : i ≤ m+1) (hr : 0 < r) :
    dynRay g (direction (angleAfter i a)) r ∉ characteristicSector g x a b ∧
    dynRay g (direction (angleAfter i b)) r ∉ characteristicSector g x a b := by
  have he := gap_end h hi
  have ht := h.landing.left.chart
  exact ⟨missing_direction h.landing h.lower h.upper (direction_norm _) hr
      (fun _ hw => (he _ hw).1)
      (fun _ _ hs => ray_direction_eq ht (direction_norm _) (direction_norm _) hs hr),
    missing_direction h.landing h.lower h.upper (direction_norm _) hr
      (fun _ hw => (he _ hw).2)
      (fun _ _ hs => ray_direction_eq ht (direction_norm _) (direction_norm _) hs hr)⟩

theorem boundary_avoids (h : CharacteristicGap c g x a b m) (hi : i ≤ m+1) :
    ∀ y ∈ frontier (characteristicSector g x a b),
      (quadraticMap c)^[i] y ∉ characteristicSector g x a b := by
  have ht := h.landing.left.chart
  rw [characteristicSector,sector_frontier h.landing h.lower h.upper,trace_pair h.landing]
  intro z hz
  rcases hz with hz | (⟨t,ht',rfl⟩ | ⟨t,ht',rfl⟩)
  · rw [show z = x from hz]
    exact landing_avoids (orbit_pair h i).left (base_sector h).2
      (fun _ hr => (orbit_avoids h hi hr).1)
  · have hh : 0 < t := ht'
    rw [arc_after ht hh]
    exact (orbit_avoids h hi (by positivity)).1
  · have hh : 0 < t := ht'
    rw [arc_after ht hh]
    exact (orbit_avoids h hi (by positivity)).2

end LeanLibrary.CharacteristicBoundary
