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

theorem exterior_open_point {g : ℂ → ℂ} {c x u : ℂ} (h : RayEnd c g u x) :
    IsOpen (outside c) ∧ ∃ w ∈ outside c, w ≠ x := by
  -- BEGIN PROOF
  have ho : IsOpen (outside c) := (filled_compact c).isClosed.isOpen_compl
  have hw : dynRay g u 1 ∈ outside c :=
    h.chart.bijective.mapsTo (ray_arg h.unit zero_lt_one).1
  exact ⟨ho, dynRay g u 1, hw, fun he => (outside_iff.mp hw) (he.symm ▸ end_inside h)⟩
  -- END PROOF

end LeanLibrary.SectorExterior
