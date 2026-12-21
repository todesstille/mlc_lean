module

public import LeanLibrary.ComplexDynamics.CriticalOrbit.Defs

public section

namespace LeanLibrary.CriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalPetal

theorem value_height : height criticalValue = 27/2 := by
  -- BEGIN PROOF
  have he : (-(-4 / 27 : ℂ) / 2)⁻¹ = ((27 / 2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [height, criticalValue, he, ofReal_re]
  -- END PROOF

end LeanLibrary.CriticalOrbit
