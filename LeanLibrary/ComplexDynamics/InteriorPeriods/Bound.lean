module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem sample_bound {U : Set ℂ} (hU : U ⊆ mandelbrotSet) (m : ℕ) :
    TauCeti.IsLocallyBoundedOn (sample m) U := by
  -- BEGIN PROOF
  refine TauCeti.isLocallyBoundedOn_def.mpr (fun K hK _ ↦ ⟨2, fun i c hc ↦ ?_⟩)
  exact (mem_mandelbrotSet_iff_forall_norm_iterate_le_two.mp (hU (hK hc))) (m*i)
  -- END PROOF

end LeanLibrary.InteriorPeriods
