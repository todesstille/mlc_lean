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

theorem distinct_periods_boundary {p q : ℕ} {a b c : ℂ} (hne : p ≠ q) (ht : Touch p q a b c)
    (he : ∀ U : Set ℂ, IsOpen U → IsPreconnected U → U ⊆ mandelbrotSet → c ∈ U → p = q) :
    c ∈ frontier mandelbrotSet := by
  -- BEGIN PROOF
  refine ⟨subset_closure ((region_compact p a).2 ht.1), ?_⟩
  intro hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  exact hne (he (ball c r) isOpen_ball (convex_ball c r).isPreconnected hball (mem_ball_self hr))
  -- END PROOF

end LeanLibrary.InteriorPeriods
