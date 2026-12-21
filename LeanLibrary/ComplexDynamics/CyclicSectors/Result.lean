module

public import LeanLibrary.ComplexDynamics.CyclicSectors.Start
public import LeanLibrary.ComplexDynamics.CyclicSectors.Step
public import LeanLibrary.ComplexDynamics.CyclicSectors.Forward
public import LeanLibrary.ComplexDynamics.CyclicSectors.Disjoint
public import LeanLibrary.ComplexDynamics.CyclicSectors.Depth
public import LeanLibrary.ComplexDynamics.CyclicSectors.NoRepeat

public section
noncomputable section

namespace LeanLibrary.CyclicSectors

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

variable {g : ℂ → ℂ} {c x : ℂ} {p : ℕ} {U V : ℕ → ℂ} {d : ℕ → ℝ}

theorem first_pass (h : SectorCycle c g x p U V d) :
    ∀ i < p, (quadraticMap c)^[i] c ∈ phaseSector g x U V i :=
  cycle_orbit (cycle_start h).2 (fun _ hi => cycle_step h hi)

theorem first_pass_injective (h : SectorCycle c g x p U V d) :
    InjOn (fun i : ℕ => (quadraticMap c)^[i] c) (Iio p) := by
  refine avoid_repetitions (first_pass h) (fun i hi => sector_excludes_tip (h.data i hi)) ?_
  intro i hi j hj hn hz
  exact filled_distinct_phases h.toSectorFan hi hj hn (cycle_filled (h.data i hi).parameter i)
    (subset_closure (first_pass h i hi)) (subset_closure hz)

end LeanLibrary.CyclicSectors
