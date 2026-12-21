module

public import LeanLibrary.ComplexDynamics.TurnFactorization.Defs

public section

namespace LeanLibrary.TurnFactorization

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

theorem log_product_endpoint {A B D U V W : unitInterval → ℂ} (h : ∀ s, D (s*s) = A s * B s)
    (ha : PathLog A U) (hb : PathLog B V) (hd : PathLog D W) :
    W 1 = U 1 + V 1 := by
  -- BEGIN PROOF
  have hs : Continuous (fun s : unitInterval => s * s) := by
    apply continuous_induced_rng.2
    exact continuous_subtype_val.mul continuous_subtype_val
  have hw : PathLog (fun s => A s * B s) (fun s => W (s * s)) := by
    refine ⟨hd.continuous.comp hs, ?_, ?_⟩
    · simpa only [zero_mul] using hd.initial
    · intro s
      exact (hd.identity (s * s)).trans (h s)
  simpa only [one_mul] using congrFun (path_unique hw (path_log_product ha hb)) 1
  -- END PROOF

end LeanLibrary.TurnFactorization
