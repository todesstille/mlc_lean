module

public import LeanLibrary.ComplexDynamics.SectorBound.Defs

public section

namespace LeanLibrary.SectorBound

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

theorem probe_bound {g : ℂ → ℂ} {c x u v z : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hc : c ∈ mandelbrotSet) (hx : AvoidsZero c x)
    (hz : z ∈ outside c) (ho : z ∈ offPair g u v x) :
    |separation g u v x z| < 2 * Real.pi := by
  -- BEGIN PROOF
  obtain ⟨q, y, hxy, hl, he⟩ := exterior_probe h k hc hx hz ho
  rw [he]
  exact (other_endpoint h k hl hxy).2
  -- END PROOF

end LeanLibrary.SectorBound
