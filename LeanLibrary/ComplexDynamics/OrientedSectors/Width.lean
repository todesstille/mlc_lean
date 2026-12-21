module

public import LeanLibrary.ComplexDynamics.OrientedSectors.Defs

public section

namespace LeanLibrary.OrientedSectors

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

theorem direction_width {a b : ℝ} (ha : a < b) (hb : b < a+1) :
    angularWidth (direction a) (direction b) (b-a) := by
  -- BEGIN PROOF
  refine ⟨sub_pos.mpr ha, by linarith, ?_⟩
  simp only [direction, ← Complex.exp_sub, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 1
  ring
  -- END PROOF

end LeanLibrary.OrientedSectors
