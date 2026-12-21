module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem chart_petal_open {c a u : ℂ} {m ν : ℕ} (C : Chart c a u ν m) :
    IsOpen C.petal := by
  -- BEGIN PROOF
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨W, hW, rfl⟩
  have hp : C.R < W.re := hW
  have hn := C.radius.trans hp
  have ho : IsOpen {w : ℂ | C.R < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hm := (C.analytic W hn).hasStrictDerivAt.map_nhds_eq (C.regular W hn)
  rw [← hm]
  exact Filter.image_mem_map (ho.mem_nhds hW)
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
