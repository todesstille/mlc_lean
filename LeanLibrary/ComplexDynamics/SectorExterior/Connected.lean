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

theorem constant_on_sector {g : ℂ → ℂ} {c x u v y z : ℂ} {S : Set ℂ} (h : RayEnd c g u x)
    (k : RayEnd c g v x) (hs : IsPreconnected S) (hi : S ⊆ offPair g u v x)
    (hy : y ∈ S) (hz : z ∈ S) :
    separation g u v x y = separation g u v x z := by
  -- BEGIN PROOF
  refine hs.induction₂ (fun a b => separation g u v x a = separation g u v x b)
    ?_ (fun _ _ _ _ _ _ hab hbc => hab.trans hbc) (fun _ _ _ _ hab => hab.symm) hy hz
  intro a ha
  exact ((local_separation h k (hi ha)).filter_mono nhdsWithin_le_nhds).mono
    fun _ hb => hb.2.symm
  -- END PROOF

end LeanLibrary.SectorExterior
