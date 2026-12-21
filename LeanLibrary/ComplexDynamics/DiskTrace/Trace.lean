module

public import LeanLibrary.ComplexDynamics.DiskTrace.Plane
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-! DiskTrace — Trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DiskTrace

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
variable {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

/-- The trace in orthonormal real and imaginary coordinates. -/
def boundary (hp : p ≠ ∞) (x : ℂ) (hr : 0 < r) :=
  (W1p.frontierTrace hp (lipschitz x hr) (bounded x r)).comp
    (W1p.compAffineIsometryEquivL axes.symm (pullback x r))

theorem same_iff (hp : p ≠ ∞) (hr : 0 < r)
    (u v : W1p volume (disk x r) p) :
    boundary hp x hr u = boundary hp x hr v ↔
      u-v ∈ w1p0Submodule volume (disk x r) p :=
  (W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq
    hp (lipschitz x hr) (bounded x r) axes (pullback x r) u v).symm

theorem zero_iff (hp : p ≠ ∞) (hr : 0 < r)
    (u : W1p volume (disk x r) p) :
    boundary hp x hr u = 0 ↔ u ∈ w1p0Submodule volume (disk x r) p := by
  simpa only [map_zero,sub_zero] using same_iff hp hr u 0

end LeanLibrary.DiskTrace
