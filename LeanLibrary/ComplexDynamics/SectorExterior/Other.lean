module

public import LeanLibrary.ComplexDynamics.SectorExterior.Defs

public section

namespace LeanLibrary.SectorExterior

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer

theorem other_endpoint {g : ℂ → ℂ} {c x y u v w : ℂ} (h : RayEnd c g u x)
    (k : RayEnd c g v x) (l : RayEnd c g w y) (hn : x ≠ y) :
    separation g u v x y = angularGap u w - angularGap v w ∧
      |separation g u v x y| < 2 * Real.pi := by
  -- BEGIN PROOF
  have he : separation g u v x y = angularGap u w - angularGap v w := by
    unfold separation
    linarith [reciprocity h l hn, reciprocity k l hn]
  have hu : |angularGap u w| < Real.pi := angle_gap h.unit l.unit (different_directions h l hn)
  have hv : |angularGap v w| < Real.pi := angle_gap k.unit l.unit (different_directions k l hn)
  refine ⟨he, ?_⟩
  rw [he, abs_lt]
  obtain ⟨huLower, huUpper⟩ := abs_lt.mp hu
  obtain ⟨hvLower, hvUpper⟩ := abs_lt.mp hv
  exact ⟨by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.SectorExterior
