module

public import LeanLibrary.ComplexDynamics.ExteriorSector.Between
public import LeanLibrary.ComplexDynamics.ExteriorSector.Tip
public import LeanLibrary.ComplexDynamics.ExteriorSector.Comparison
public import LeanLibrary.ComplexDynamics.ExteriorSector.Test
public import LeanLibrary.ComplexDynamics.ExteriorSector.Wrap
public import LeanLibrary.ComplexDynamics.ExteriorSector.Reverse

public section
noncomputable section

namespace LeanLibrary.ExteriorSector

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b t r : ℝ}

theorem between_rays (h : LandingPair c g x (direction a) (direction b))
    (ha : a < t) (hb : t < b) (hu : b < a+1) (hr : 0 < r) :
    dynRay g (direction t) r ∈ raySector g x (direction a) (direction b) := by
  obtain ⟨q,hq,y,hn,l⟩ := rational_test h (ha.trans hb)
  have he := arc_comparison h hr (fun _ hz => arc_avoids h hz.1 hz.2 hu hr)
    (t := t) ⟨ha,hb⟩ hq
  refine ⟨arc_avoids h ha hb hu hr,?_⟩
  rw [he,separation_on_ray h.left h.right l hn hr]
  exact landing_inside h hq.1 hq.2 hu l hn

theorem beyond_rays (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hb : b < t) (hu : t < a+1) (hr : 0 < r) :
    dynRay g (direction t) r ∈ raySector g x (direction b) (direction a) := by
  have he : direction (a+1) = direction a := by simpa using direction_periodic a 1
  have k : LandingPair c g x (direction b) (direction (a+1)) := by
    rw [he]
    exact reverse_data h
  have hl := between_rays k hb hu (by linarith) hr
  rwa [he] at hl

end LeanLibrary.ExteriorSector
