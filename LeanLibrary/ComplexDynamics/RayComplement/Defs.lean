module

public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

def offRay (g : ℂ → ℂ) (u x : ℂ) : Set ℂ :=
  {y | ∀ s, rayDifference g u x y s ≠ 0}

def offPair (g : ℂ → ℂ) (u v x : ℂ) : Set ℂ := offRay g u x ∩ offRay g v x

def separation (g : ℂ → ℂ) (u v x y : ℂ) := turn g u x y - turn g v x y

end LeanLibrary.RayComplement
