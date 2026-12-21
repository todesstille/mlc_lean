module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential

theorem path_endpoints {H : ℂ → ℂ} {F : unitInterval × ℂ → ℂ} (h : Motion H F)
    (w : puncturedPlane) : quotientPath F (0,w) = 1 ∧
      quotientPath F (1,w) = (H w.val - H 0) / w.val := by
  -- BEGIN PROOF
  have hn : w.val ≠ 0 := by
    simpa only [puncturedPlane, mem_compl_iff, mem_singleton_iff] using w.property
  constructor
  · simp only [quotientPath, h.start, sub_zero, div_self hn]
  · simp only [quotientPath, h.finish]
  -- END PROOF

end LeanLibrary.DirectMotion
