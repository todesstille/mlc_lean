module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem inside_mandelbrot {p : ℕ} (ho : IsOpen (locus p))
    (ha : ∀ c z, Attracts p c z → Dynamics.IsAttractingPeriodicPt (quadraticMap c) p z) :
    locus p ⊆ interior mandelbrotSet := by
  -- BEGIN PROOF
  refine interior_maximal ?_ ho
  rintro c ⟨z, hz⟩
  exact Complex.mem_mandelbrotSet_of_isAttractingPeriodicPt (ha c z hz)
  -- END PROOF

end LeanLibrary.HyperbolicComponents
