module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem principal_support {a : ℂ} {P : Set ℂ} {H : ℂ → ℂ}
    (hp : P.Finite) (ha : AnalyticOnNhd ℂ H Pᶜ) (h : Principal a H) :
    UnboundedSupport H := by
  -- BEGIN PROOF
  rcases h with hs | hd
  · exact support_of_residue hp ha hs
  · exact support_of_pole hp ha hd
  -- END PROOF

end LeanLibrary.NeutralCycles
