module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem translate_projects {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {a : ℂ} {m : ℕ}
    (hm : P.coord (f^[m] a) = P.coord a + m)
    (he : project P (f^[m] a) = project P a ↔ ∃ j : ℤ, P.coord (f^[m] a) = P.coord a + j) :
    project P (f^[m] a) = project P a := by
  -- BEGIN PROOF
  exact he.mpr ⟨(m : ℤ), by simpa only [Int.cast_natCast] using hm⟩
  -- END PROOF

end LeanLibrary.PetalProjection
