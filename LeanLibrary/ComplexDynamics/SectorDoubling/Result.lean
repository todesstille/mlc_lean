module

public import LeanLibrary.ComplexDynamics.SectorDoubling.Next
public import LeanLibrary.ComplexDynamics.SectorDoubling.Pair
public import LeanLibrary.ComplexDynamics.SectorDoubling.Sum
public import LeanLibrary.ComplexDynamics.SectorDoubling.Critical
public import LeanLibrary.ComplexDynamics.SectorDoubling.Value
public import LeanLibrary.ComplexDynamics.SectorDoubling.Half
public import LeanLibrary.ComplexDynamics.SectorDoubling.Shift

public section
noncomputable section

namespace LeanLibrary.SectorDoubling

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

variable {g : ℂ → ℂ} {c x u v y : ℂ}

theorem next_pair (h : LandingPair c g x u v) : LandingPair c g (quadraticMap c x) (u^2) (v^2) :=
  ⟨h.parameter,(avoids_next h.orbit).1,(avoids_next h.orbit).2,
    next_endpoint h.left h.parameter,next_endpoint h.right h.parameter⟩

theorem pair_bound (h : LandingPair c g x u v) (hy : y ∈ offPair g u v x) :
    |separation g u v x y| < 2*Real.pi :=
  sector_bound h.left h.right h.parameter h.orbit hy

theorem critical_turn (h : LandingPair c g x u v) :
    separation g u v x 0 = separation g u v x (-x) ∧
    c ∈ offPair g (u^2) (v^2) (quadraticMap c x) ∧
    separation g (u^2) (v^2) (quadraticMap c x) c = 2*separation g u v x (-x) := by
  obtain ⟨ha,hb⟩ := zero_off h
  have k := next_pair h
  obtain ⟨hd,he⟩ := at_critical ((double_domain h k 0).mpr ⟨ha,hb⟩)
    (double_separation h k ha hb)
  have hs := critical_short (pair_bound k hd) he
  have hz := short_reference h.left h.right h.nonzero ha hs
  exact ⟨hz,hd,he.trans (congrArg (fun r : ℝ => 2*r) hz)⟩

end LeanLibrary.SectorDoubling
