module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem cancel_correction {g : ℂ → ℂ} {u v x y z C : ℂ}
    (hu : rayLog g u x z 1 = rayLog g u x y 1 + C)
    (hv : rayLog g v x z 1 = rayLog g v x y 1 + C) :
    separation g u v x z = separation g u v x y := by
  -- BEGIN PROOF
  rw [separation, separation]
  unfold turn
  rw [hu, hv, Complex.add_im, Complex.add_im]
  ring
  -- END PROOF

end LeanLibrary.RayComplement
